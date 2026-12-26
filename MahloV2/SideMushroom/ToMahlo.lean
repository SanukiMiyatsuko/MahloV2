import MahloV2.SideMushroom.isOT
import MahloV2.WF.Wmax

/-! SideMushroom の可算な標準形から、新しい ocf-mahlo の可算な標準形への狭義単調な写像 `toMahlo`
（`toMahlo_wnf`・`toMahlo_lt`）。

番号の上限 `N` を決めた写像 `E N` を先に作る。`P i b Z` は階 `i + 1` の `Ξ`（またはそれを崩壊先とする `Ψ`）に写す。
`b` の中の添字 `i` 以下の部分（葉）は、`P i b Z` の値より大きいことがあるので、そのまま引数に入れられない。
そこで葉 `u` を、初めて `u` 以上の葉が出るところで `b` を打ち切って `u` を置いた項の値に替える（`K`）。
末尾の葉がそれまでのどの葉よりも大きいときだけ、その葉を引数とする `Ψ` にする（`g`）。
最後に、可算な標準形では添字の上限が先頭の項で決まることを使って、`N` ごとの写像をつなぐ（`toMahlo`）。 -/

namespace SideMushroom

open T
open MahloOCF (Tm Lt Le WNF inC lev)

/-! ## 葉 -/

variable {i k n : Nat} {b b' c r u v w x y z t : T}

instance decLe (s t : T) : Decidable (s ≤ t) := inferInstanceAs (Decidable (_ ∨ _))

/-- `x` を添字 `n` 以上の節だけ通って下りたときに着く、添字が `n` 未満で始まる部分 `u`（`x` の葉） -/
inductive Lf (n : Nat) : T → T → Prop
  | here {a s t} : a < n → Lf n (P a s t) (P a s t)
  | l {a s t w} : n ≤ a → Lf n s w → Lf n (P a s t) w
  | r {a s t w} : n ≤ a → Lf n t w → Lf n (P a s t) w

/-- 添字 `i` 以下の葉のうち初めて `u` 以上になるところで `x` を打ち切り、そこに `u` を置いたもの -/
def ins (i : Nat) : T → T → Option T
  | Z, _ => none
  | P k x y, u =>
    if k ≤ i then if u ≤ P k x y then some u else none
    else match ins i x u with
      | some r => some (P k r Z)
      | none => (ins i y u).map (P k x)

/-- 末尾の葉（なければ `Z`） -/
def lst (i : Nat) : T → T
  | Z => Z
  | P k x y => if k ≤ i then P k x y else if y = Z then lst i x else lst i y

theorem ins_leaf (h : k ≤ i) : ins i (P k x y) u = if u ≤ P k x y then some u else none := by
  rw [ins, ite_eq_left h]

theorem ins_node (h : i < k) : ins i (P k x y) u = match ins i x u with
    | some r => some (P k r Z)
    | none => (ins i y u).map (P k x) := by rw [ins, ite_eq_right (Nat.not_le_of_lt h)]

/-- 節での場合分け -/
theorem ins_cases (h : i < k) (e : ins i (P k x y) u = some r) :
    (∃ r', ins i x u = some r' ∧ r = P k r' Z) ∨ ins i x u = none ∧ ∃ r', ins i y u = some r' ∧ r = P k x r' := by
  rw [ins_node h] at e
  split at e
  · exact .inl ⟨_, ‹_›, (Option.some.inj e).symm⟩
  · obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.1 e
    exact .inr ⟨‹_›, r', h1, h2.symm⟩

theorem ins_l (h : i < k) (e : ins i x u = some r) : ins i (P k x y) u = some (P k r Z) := by
  rw [ins_node h, e]

theorem ins_r (h : i < k) (e : ins i x u = none) (e' : ins i y u = some r) :
    ins i (P k x y) u = some (P k x r) := by rw [ins_node h, e, e']; rfl

theorem ins_none (h : i < k) (e : ins i x u = none) (e' : ins i y u = none) : ins i (P k x y) u = none := by
  rw [ins_node h, e, e']; rfl

theorem ins_none_iff (h : i < k) : ins i (P k x y) u = none ↔ ins i x u = none ∧ ins i y u = none := by
  refine ⟨fun e => ?_, fun e => ins_none h e.1 e.2⟩
  rw [ins_node h] at e
  split at e
  · exact absurd e nofun
  · exact ⟨‹_›, Option.map_eq_none_iff.1 e⟩

theorem ins_ne_none (h : Lf (i + 1) x w) (hu : u ≤ w) : ins i x u ≠ none := by
  induction h with
  | here h => rw [ins_leaf (Nat.le_of_lt_succ h), ite_eq_left hu]; nofun
  | l h _ ih => exact fun e => ih hu ((ins_none_iff h).1 e).1
  | r h _ ih => exact fun e => ih hu ((ins_none_iff h).1 e).2

theorem ins_self (h : Lf (i + 1) x u) : ∃ r, ins i x u = some r :=
  Option.ne_none_iff_exists'.1 (ins_ne_none h (.inr rfl))

theorem ins_none_mono (h : w ≤ v) : ins i x w = none → ins i x v = none := by
  induction x with
  | Z => exact id
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · rw [ins_none_iff hk, ins_none_iff hk]; exact .imp ihx ihy
    · rw [ins_leaf hk, ins_leaf hk]
      split
      · nofun
      · exact fun _ => ite_eq_right fun h' => ‹¬ _› (le_le h h')

theorem size_pos : x ≠ Z → 0 < size x := by cases x <;> simp [size]

/-- `u` を入れると、もとの葉が一つ減る -/
theorem ins_size0 : ins i x u = some r → size r < size x + size u := by
  induction x generalizing r with
  | Z => nofun
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · intro e
      obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · have := ihx h; simp only [size]; omega
      · have := ihy h; simp only [size]; omega
    · rw [ins_leaf hk]
      split
      · rintro ⟨⟩; simp only [size]; omega
      · nofun

theorem Lf.size (h : Lf n x u) : size u ≤ size x := by
  induction h with
  | here => exact .refl
  | l _ _ ih | r _ _ ih => simp only [T.size]; omega

theorem ins_size (h : Lf (i + 1) x u) : ins i x u = some r → size r < size x ∨ r = x := by
  induction h generalizing r with
  | here h => rw [ins_leaf (Nat.le_of_lt_succ h), ite_eq_left (.inr rfl)]; exact fun e => .inr (Option.some.inj e).symm
  | @l k x y u h _ ih =>
    intro e
    obtain ⟨r', h, rfl⟩ | ⟨h, _⟩ := ins_cases h e
    · obtain h | rfl := ih h
      · simp only [size]; omega
      · cases y <;> simp [size]
    · exact absurd h (ins_ne_none ‹_› (.inr rfl))
  | @r k x y u h hu ih =>
    intro e
    obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases h e
    · have := ins_size0 h
      have := hu.size
      simp only [size]; omega
    · obtain h | rfl := ih h
      · simp only [size]; omega
      · exact .inr rfl

theorem lst_size : size (lst i x) ≤ size x := by
  induction x with
  | Z => exact .refl
  | P k x y ihx ihy =>
    rw [lst]
    split
    · exact .refl
    · split <;> simp only [size] <;> omega

theorem lst_Lf : lst i x = Z ∨ Lf (i + 1) x (lst i x) := by
  induction x with
  | Z => exact .inl rfl
  | P k x y ihx ihy =>
    rw [lst]
    split
    · exact .inr (.here (Nat.lt_succ_of_le ‹_›))
    have h := Nat.lt_of_not_le ‹_›
    split
    · exact ihx.imp id (.l h)
    · exact ihy.imp id (.r h)

/-- 打ち切っても変わらないのは、末尾の葉を入れたときだけ -/
theorem lst_ins (h : ins i x u = some x) : u = lst i x := by
  induction x with
  | Z => nomatch h
  | P k x y ihx ihy =>
    rw [lst]
    split
    · rw [ins_leaf ‹_›] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
    obtain ⟨r', h, e⟩ | ⟨_, r', h, e⟩ := ins_cases (Nat.lt_of_not_le ‹_›) h
    · injection e with _ e1 e2; subst e1; rw [ite_eq_left e2]; exact ihx h
    · injection e with _ _ e2; subst e2
      rw [ite_eq_right (by rintro rfl; nomatch h)]; exact ihy h

theorem ins_Z_ne (h : ins i x Z = some x) : False := by
  have := ins_size0 h; simp [size] at this

theorem ins_Lf (e : ins i x u = some r) (hn : n ≤ i + 1) : Lf n r v → Lf n x v ∨ Lf n u v := by
  induction x generalizing r with
  | Z => nomatch e
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · rintro (h' | ⟨_, h'⟩ | ⟨_, h'⟩)
        · exfalso; omega
        · exact (ihx h h').imp (.l ‹_›) id
        · nomatch h'
      · rintro (h' | ⟨_, h'⟩ | ⟨_, h'⟩)
        · exfalso; omega
        · exact .inl (.l ‹_› h')
        · exact (ihy h h').imp (.r ‹_›) id
    · rw [ins_leaf hk] at e
      split at e
      · cases e; exact .inr
      · nomatch e

/-- 葉の葉 -/
theorem Lf.trans (hn : n ≤ i) (h : Lf i x w) (h' : Lf n w v) : Lf n x v := by
  induction h with
  | here => exact h'
  | l h _ ih => exact .l (Nat.le_trans hn h) (ih h')
  | r h _ ih => exact .r (Nat.le_trans hn h) (ih h')

theorem Lf.split (hn : n ≤ i) (h : Lf n x v) : ∃ w, Lf i x w ∧ Lf n w v := by
  induction h with
  | here h => exact ⟨_, .here (Nat.lt_of_lt_of_le h hn), .here h⟩
  | @l k x y _ h h' ih =>
    obtain hk | hk := Nat.lt_or_ge k i
    · exact ⟨_, .here hk, .l h h'⟩
    · exact ih.imp fun _ => .imp (.l hk) id
  | @r k x y _ h h' ih =>
    obtain hk | hk := Nat.lt_or_ge k i
    · exact ⟨_, .here hk, .r h h'⟩
    · exact ih.imp fun _ => .imp (.r hk) id

theorem Lf.idx (h : Lf n x u) : ∃ k y z, u = P k y z ∧ k < n := by
  induction h with
  | here h => exact ⟨_, _, _, rfl, h⟩
  | l _ _ ih | r _ _ ih => exact ih

theorem Lf.self (h : Lf n x u) : Lf n u u := by
  obtain ⟨_, _, _, rfl, hk⟩ := h.idx; exact .here hk

/-- `u` を入れたところに `u` は残る -/
theorem ins_mem (e : ins i x u = some r) (hu : Lf (i + 1) u u) : Lf (i + 1) r u := by
  induction x generalizing r with
  | Z => nomatch e
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · exact .l hk (ihx h)
      · exact .r hk (ihy h)
    · rw [ins_leaf hk] at e
      split at e
      · cases e; exact hu
      · nomatch e

theorem ins_top (e : ins i x u = some r) (hu : top u ≤ top x) : top r ≤ top x := by
  suffices ∀ m, top x ≤ m → top u ≤ m → top r ≤ m from this _ .refl hu
  intro m
  clear hu
  induction x generalizing r with
  | Z => nomatch e
  | P k x y ihx ihy =>
    intro h1 h2
    simp only [top, Nat.max_le] at h1
    obtain hk | hk := Nat.lt_or_ge i k
    · obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · simp only [top, Nat.max_le]; exact ⟨h1.1, ihx h h1.2.1 h2, Nat.zero_le _⟩
      · simp only [top, Nat.max_le]; exact ⟨h1.1, h1.2.1, ihy h h1.2.2 h2⟩
    · rw [ins_leaf hk] at e
      split at e
      · cases e; exact h2
      · nomatch e

theorem Lf.top (h : Lf n x u) : top u ≤ top x := by
  induction h with
  | here => exact .refl
  | l _ _ ih | r _ _ ih => simp only [T.top]; omega

/-! ## 葉の値と比較 -/

variable {ρ ρ' ρ₁ ρ₂ ρ₃ κ κ' : T → Tm} {S S' : T → Prop} {N j m : Nat}

/-- `S` の葉に `M_n` 以下の標準形を狭義単調に割り当てること -/
structure Ok (n : Nat) (ρ : T → Tm) (S : T → Prop) : Prop where
  wnf : ∀ {u}, S u → WNF (ρ u)
  ne : ∀ {u}, S u → ρ u ≠ .zero
  top : ∀ {u}, S u → Lt (ρ u) (.M n) ∨ ρ u = .M n
  mono : ∀ {u v}, S u → S v → u < v → Lt (ρ u) (ρ v)

theorem Ok.sub (h : Ok n ρ S) (hs : ∀ u, S' u → S u) : Ok n ρ S' :=
  ⟨fun h' => h.wnf (hs _ h'), fun h' => h.ne (hs _ h'), fun h' => h.top (hs _ h'),
    fun h1 h2 => h.mono (hs _ h1) (hs _ h2)⟩

theorem Ok.lt_of (h : Ok n ρ S) (hu : S u) (hv : S v) (hl : Lt (ρ u) (ρ v)) : u < v :=
  (total u v).resolve_right fun h' => h'.elim
    (fun h' => (h.mono hv hu h').asymmY (h.wnf hv) (h.wnf hu) hl) fun e => (e ▸ hl).irrefl

theorem Ok.inj (h : Ok n ρ S) (hu : S u) (hv : S v) (e : ρ u = ρ v) : u = v :=
  (total u v).elim (fun h' => ((h.mono hu hv h').ne e).elim) fun h' => h'.elim
    (fun h' => ((h.mono hv hu h').ne e.symm).elim) Eq.symm

/-- 葉の値も込めた `x < y`。初めて違うところまでは葉の値も一致している -/
inductive Df (n : Nat) (ρ ρ' : T → Tm) : T → T → Prop
  | z {a s t} : Df n ρ ρ' Z (P a s t)
  | lf {a s t a' s' t'} : a < n → a' < n → Lt (ρ (P a s t)) (ρ' (P a' s' t')) → P a s t < P a' s' t' →
      Df n ρ ρ' (P a s t) (P a' s' t')
  | ix {a s t a' s' t'} : a < a' → n ≤ a' → Df n ρ ρ' (P a s t) (P a' s' t')
  | c1 {a s t s' t'} : n ≤ a → Df n ρ ρ' s s' → Df n ρ ρ' (P a s t) (P a s' t')
  | c2 {a s t t'} : n ≤ a → (∀ u, Lf n s u → ρ u = ρ' u) → Df n ρ ρ' t t' → Df n ρ ρ' (P a s t) (P a s t')

theorem Df.lt (h : Df n ρ ρ' x y) : x < y := by
  induction h with
  | z => trivial
  | lf _ _ _ h => exact h
  | ix h => exact .inl h
  | c1 _ _ ih => exact lt_P1 ih
  | c2 _ _ _ ih => exact lt_P2 ih

theorem Df.of_lt (hm : ∀ u v, Lf n x u → Lf n y v → u < v → Lt (ρ u) (ρ v)) (h : x < y) : Df n ρ ρ x y := by
  induction x generalizing y with
  | Z => cases y with
    | Z => exact h.elim
    | P => exact .z
  | P k x x' ih1 ih2 => cases y with
    | Z => exact h.elim
    | P l y y' =>
      obtain hl | hl := Nat.lt_or_ge l n
      · have hk := Nat.lt_of_le_of_lt (idx_le (.inl h)) hl
        exact .lf hk hl (hm _ _ (.here hk) (.here hl) h) h
      · obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h
        · exact .ix h hl
        · exact .c1 hl (ih1 (fun u v h1 h2 => hm u v (.l hl h1) (.l hl h2)) h)
        · exact .c2 hl (fun _ _ => rfl) (ih2 (fun u v h1 h2 => hm u v (.r hl h1) (.r hl h2)) h)

theorem Df.congr (h : Df n ρ₁ ρ₂ x y) (h' : ∀ u, Lf n y u → ρ₂ u = ρ₃ u) : Df n ρ₁ ρ₃ x y := by
  induction h with
  | z => exact .z
  | lf h1 h2 h3 h4 => exact .lf h1 h2 (h' _ (.here h2) ▸ h3) h4
  | ix h1 h2 => exact .ix h1 h2
  | c1 h1 _ ih => exact .c1 h1 (ih fun u hu => h' u (.l h1 hu))
  | c2 h1 h2 _ ih => exact .c2 h1 (fun u hu => (h2 u hu).trans (h' u (.l h1 hu))) (ih fun u hu => h' u (.r h1 hu))

theorem Df.congr' (h : Df n ρ₂ ρ₃ x y) (h' : ∀ u, Lf n x u → ρ₁ u = ρ₂ u) : Df n ρ₁ ρ₃ x y := by
  induction h with
  | z => exact .z
  | lf h1 h2 h3 h4 => exact .lf h1 h2 (h' _ (.here h1) ▸ h3) h4
  | ix h1 h2 => exact .ix h1 h2
  | c1 h1 _ ih => exact .c1 h1 (ih fun u hu => h' u (.l h1 hu))
  | c2 h1 h2 _ ih => exact .c2 h1 (fun u hu => (h' u (.l h1 hu)).trans (h2 u hu)) (ih fun u hu => h' u (.r h1 hu))

theorem Df.trans (h : Df n ρ₁ ρ₂ x y) (h' : Df n ρ₂ ρ₃ y z) (h1 : ∀ u, Lf n x u → WNF (ρ₁ u))
    (h2 : ∀ u, Lf n y u → WNF (ρ₂ u)) (h3 : ∀ u, Lf n z u → WNF (ρ₃ u)) : Df n ρ₁ ρ₃ x z := by
  induction h generalizing z with
  | z => cases z with
    | Z => exact (not_lt_Z _ h'.lt).elim
    | P => exact .z
  | lf a1 a2 a3 a4 => cases h' with
    | lf b1 b2 b3 b4 =>
      exact .lf a1 b2 (MahloOCF.transY (h1 _ (.here a1)) (h2 _ (.here a2)) (h3 _ (.here b2)) a3 b3) (T.trans a4 b4)
    | ix b1 b2 => exact .ix (Nat.lt_of_lt_of_le a1 b2) b2
    | c1 b1 | c2 b1 => exfalso; omega
  | ix a1 a2 => cases h' with
    | lf => exfalso; omega
    | ix b1 b2 => exact .ix (Nat.lt_trans a1 b1) b2
    | c1 b1 | c2 b1 => exact .ix a1 a2
  | c1 a1 a2 ih => cases h' with
    | lf => exfalso; omega
    | ix b1 b2 => exact .ix b1 b2
    | c1 b1 b2 => exact .c1 a1 (ih b2 (fun u hu => h1 u (.l a1 hu)) (fun u hu => h2 u (.l a1 hu))
        fun u hu => h3 u (.l a1 hu))
    | c2 b1 b2 b3 => exact .c1 a1 (a2.congr b2)
  | c2 a1 a2 a3 ih => cases h' with
    | lf => exfalso; omega
    | ix b1 b2 => exact .ix b1 b2
    | c1 b1 b2 => exact .c1 a1 (b2.congr' a2)
    | c2 b1 b2 b3 => exact .c2 a1 (fun u hu => (a2 u hu).trans (b2 u hu)) (ih b3 (fun u hu => h1 u (.r a1 hu))
        (fun u hu => h2 u (.r a1 hu)) fun u hu => h3 u (.r a1 hu))

/-- 打ち切ると小さくなる -/
theorem ins_le (hn : n ≤ i + 1) (h : Ok n ρ S) (hx : ∀ v, Lf n x v → S v) (hu : ∀ v, Lf n u v → S v)
    (e : ins i x u = some r) : r = x ∨ Df n ρ ρ r x := by
  induction x generalizing r with
  | Z => nomatch e
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · have hk' := Nat.le_trans hn hk
      obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · obtain rfl | h := ihx (fun v hv => hx v (.l hk' hv)) h
        · cases y with
          | Z => exact .inl rfl
          | P => exact .inr (.c2 hk' (fun _ _ => rfl) .z)
        · exact .inr (.c1 hk' h)
      · exact (ihy (fun v hv => hx v (.r hk' hv)) h).imp (congrArg _) (.c2 hk' fun _ _ => rfl)
    · rw [ins_leaf hk] at e
      split at e
      · cases e
        obtain h' | h' := ‹_ ≤ _›
        · exact .inr (.of_lt (fun _ _ h1 h2 => h.mono (hu _ h1) (hx _ h2)) h')
        · exact .inl h'
      · nomatch e

/-- 入れる葉が大きいほうが、打ち切った結果も大きい -/
theorem ins_mono (hn : n ≤ i + 1) (h : Ok n ρ S) (hx : ∀ v, Lf n x v → S v) (hu : ∀ v, Lf n u v → S v)
    (hr : ∀ v, Lf n x v → ρ v = ρ' v) (hw : Lf (i + 1) w w) (hD : Df n ρ ρ' u w)
    (e : ins i x u = some r) (e' : ins i x w = some z) : Df n ρ ρ' r z := by
  induction x generalizing r z with
  | Z => nomatch e
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · have hk' := Nat.le_trans hn hk
      have hx1 v hv := hx v (.l hk' hv)
      have hx2 v hv := hx v (.r hk' hv)
      obtain ⟨r', h1, rfl⟩ | ⟨h1, r', h2, rfl⟩ := ins_cases hk e
      · obtain ⟨z', h1', rfl⟩ | ⟨h1', z', h2', rfl⟩ := ins_cases hk e'
        · exact .c1 hk' (ihx hx1 (fun v hv => hr v (.l hk' hv)) h1 h1')
        · obtain rfl | h := ins_le hn h hx1 hu h1
          · have : z' ≠ Z := by rintro rfl; nomatch ins_mem h2' hw
            cases z' with
            | Z => exact absurd rfl this
            | P => exact .c2 hk' (fun v hv => hr v (.l hk' hv)) .z
          · exact .c1 hk' (h.congr fun v hv => hr v (.l hk' hv))
      · obtain ⟨z', h1', rfl⟩ | ⟨h1', z', h2', rfl⟩ := ins_cases hk e'
        · rw [ins_none_mono (.inl hD.lt) h1] at h1'; nomatch h1'
        · exact .c2 hk' (fun v hv => hr v (.l hk' hv)) (ihy hx2 (fun v hv => hr v (.r hk' hv)) h2 h2')
    · rw [ins_leaf hk] at e e'
      split at e <;> split at e' <;> first | (cases e; done) | (cases e'; done) | (cases e; cases e'; exact hD)

/-- 骨格が同じで、対応する葉の値も等しいこと -/
inductive Rel (n : Nat) (ρ ρ' : T → Tm) : T → T → Prop
  | z : Rel n ρ ρ' Z Z
  | lf {a s t a' s' t'} : a < n → a' < n → ρ (P a s t) = ρ' (P a' s' t') → Rel n ρ ρ' (P a s t) (P a' s' t')
  | nd {a s t s' t'} : n ≤ a → Rel n ρ ρ' s s' → Rel n ρ ρ' t t' → Rel n ρ ρ' (P a s t) (P a s' t')

theorem Rel.refl (h : ∀ u, Lf n x u → ρ u = ρ' u) : Rel n ρ ρ' x x := by
  induction x with
  | Z => exact .z
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge k n
    · exact .lf hk hk (h _ (.here hk))
    · exact .nd hk (ihx fun u hu => h u (.l hk hu)) (ihy fun u hu => h u (.r hk hu))

theorem Rel.inj (h : Rel n ρ ρ' x y) (h' : Rel n ρ ρ' x z) (hO : Ok n ρ' S) (hy : ∀ v, Lf n y v → S v)
    (hz : ∀ v, Lf n z v → S v) : y = z := by
  induction h generalizing z with
  | z => cases h'; rfl
  | lf a1 a2 a3 => cases h' with
    | lf b1 b2 b3 => exact hO.inj (hy _ (.here a2)) (hz _ (.here b2)) (a3.symm.trans b3)
    | nd => exfalso; omega
  | nd a1 a2 a3 ih1 ih2 => cases h' with
    | lf => exfalso; omega
    | nd b1 b2 b3 =>
      rw [ih1 b2 (fun v hv => hy v (.l a1 hv)) fun v hv => hz v (.l a1 hv),
        ih2 b3 (fun v hv => hy v (.r a1 hv)) fun v hv => hz v (.r a1 hv)]

theorem Rel.symm (h : Rel n ρ ρ' x y) : Rel n ρ' ρ y x := by
  induction h with
  | z => exact .z
  | lf h1 h2 h3 => exact .lf h2 h1 h3.symm
  | nd h1 _ _ ih1 ih2 => exact .nd h1 ih1 ih2

theorem Rel.lt (h : Rel n ρ ρ' x x') (h' : Rel n ρ ρ' y y') (hO : Ok n ρ S) (hO' : Ok n ρ' S')
    (hx : ∀ v, Lf n x v → S v) (hy : ∀ v, Lf n y v → S v) (hx' : ∀ v, Lf n x' v → S' v)
    (hy' : ∀ v, Lf n y' v → S' v) (hl : x < y) : x' < y' := by
  induction h generalizing y y' with
  | z => cases h' with
    | z => exact hl
    | lf | nd => trivial
  | lf a1 a2 a3 => cases h' with
    | z => exact hl.elim
    | lf b1 b2 b3 =>
      exact hO'.lt_of (hx' _ (.here a2)) (hy' _ (.here b2)) (a3 ▸ b3 ▸ hO.mono (hx _ (.here a1)) (hy _ (.here b1)) hl)
    | nd b1 => exact .inl (Nat.lt_of_lt_of_le a2 b1)
  | nd a1 a2 a3 ih1 ih2 => cases h' with
    | z => exact hl.elim
    | lf b1 b2 b3 => exact nn b1 (Nat.le_trans a1 (idx_le (.inl hl)))
    | nd b1 b2 b3 =>
      obtain hl | ⟨rfl, hl | ⟨rfl, hl⟩⟩ := hl
      · exact .inl hl
      · exact lt_P1 (ih1 b2 (fun v hv => hx v (.l a1 hv)) (fun v hv => hy v (.l a1 hv)) (fun v hv => hx' v (.l a1 hv))
          (fun v hv => hy' v (.l a1 hv)) hl)
      · rw [a2.inj b2 hO' (fun v hv => hx' v (.l a1 hv)) fun v hv => hy' v (.l a1 hv)]
        exact lt_P2 (ih2 b3 (fun v hv => hx v (.r a1 hv)) (fun v hv => hy v (.r a1 hv)) (fun v hv => hx' v (.r a1 hv))
          (fun v hv => hy' v (.r a1 hv)) hl)

theorem Rel.le (h : Rel n ρ ρ' x x') (h' : Rel n ρ ρ' y y') (hO : Ok n ρ S) (hO' : Ok n ρ' S')
    (hx : ∀ v, Lf n x v → S v) (hy : ∀ v, Lf n y v → S v) (hx' : ∀ v, Lf n x' v → S' v)
    (hy' : ∀ v, Lf n y' v → S' v) : x ≤ y ↔ x' ≤ y' :=
  ⟨fun hl => hl.imp (h.lt h' hO hO' hx hy hx' hy') fun e => by subst e; exact h.inj h' hO' hx' hy',
    fun hl => hl.imp (h.symm.lt h'.symm hO' hO hx' hy' hx hy) fun e => by
      subst e; exact h.symm.inj h'.symm hO hx hy⟩

/-- 骨格が同じなら、打ち切った結果も同じ骨格 -/
theorem Rel.insT (hn : n ≤ i + 1) (h : Rel n ρ ρ' x x') (h' : Rel n ρ ρ' u v) (hO : Ok n ρ S) (hO' : Ok n ρ' S')
    (hx : ∀ v, Lf n x v → S v) (hy : ∀ v, Lf n u v → S v) (hx' : ∀ v, Lf n x' v → S' v)
    (hy' : ∀ w, Lf n v w → S' w) :
    ins i x u = none ∧ ins i x' v = none ∨
      ∃ r r', ins i x u = some r ∧ ins i x' v = some r' ∧ Rel n ρ ρ' r r' := by
  have hle : ∀ {y y'}, (∀ v, Lf n y v → S v) → (∀ v, Lf n y' v → S' v) → Rel n ρ ρ' y y' → (u ≤ y ↔ v ≤ y') :=
    fun h1 h2 h => h'.le h hO hO' hy h1 hy' h2
  have key : ∀ {k k' s t s' t'}, k ≤ i → k' ≤ i → (u ≤ P k s t ↔ v ≤ P k' s' t') →
      ins i (P k s t) u = none ∧ ins i (P k' s' t') v = none ∨
      ∃ r r', ins i (P k s t) u = some r ∧ ins i (P k' s' t') v = some r' ∧ Rel n ρ ρ' r r' := by
    intro k _ s t _ _ h1 h2 h3
    rw [ins_leaf h1, ins_leaf h2]
    by_cases h : u ≤ P k s t
    · rw [ite_eq_left h, ite_eq_left (h3.1 h)]; exact .inr ⟨_, _, rfl, rfl, h'⟩
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h3.2 h')]; exact .inl ⟨rfl, rfl⟩
  induction h with
  | z => exact .inl ⟨rfl, rfl⟩
  | lf a1 a2 a3 => exact key (by omega) (by omega) (hle hx hx' (.lf a1 a2 a3))
  | @nd a s t s' t' a1 a2 a3 ih1 ih2 =>
    obtain hk | hk := Nat.lt_or_ge i a
    · obtain ⟨h1, h2⟩ | ⟨r, r', h1, h2, h3⟩ := ih1 (fun v hv => hx v (.l a1 hv)) fun v hv => hx' v (.l a1 hv)
      · obtain ⟨h3, h4⟩ | ⟨r, r', h3, h4, h5⟩ := ih2 (fun v hv => hx v (.r a1 hv)) fun v hv => hx' v (.r a1 hv)
        · exact .inl ⟨ins_none hk h1 h3, ins_none hk h2 h4⟩
        · exact .inr ⟨_, _, ins_r hk h1 h3, ins_r hk h2 h4, .nd a1 a2 h5⟩
      · exact .inr ⟨_, _, ins_l hk h1, ins_l hk h2, .nd a1 h3 .z⟩
    · exact key hk hk (hle hx hx' (.nd a1 a2 a3))

theorem Rel.lstT (hn : n ≤ i + 1) (h : Rel n ρ ρ' x x') : Rel n ρ ρ' (lst i x) (lst i x') := by
  induction h with
  | z => exact .z
  | lf a1 a2 a3 => rw [lst, lst, ite_eq_left (by omega), ite_eq_left (by omega)]; exact .lf a1 a2 a3
  | nd a1 a2 a3 ih1 ih2 =>
    rw [lst, lst]
    split
    · exact .nd a1 a2 a3
    · cases a3 <;> simpa

/-- 上の階へ持ち上げる -/
theorem Rel.lift (hn : n ≤ m) (h : Rel n ρ ρ' x x')
    (hκ : ∀ w w', Lf m x w → Lf m x' w' → Rel n ρ ρ' w w' → κ w = κ' w') : Rel m κ κ' x x' := by
  induction h with
  | z => exact .z
  | lf a1 a2 a3 => exact .lf (by omega) (by omega) (hκ _ _ (.here (by omega)) (.here (by omega)) (.lf a1 a2 a3))
  | @nd a _ _ _ _ a1 a2 a3 ih1 ih2 =>
    obtain hk | hk := Nat.lt_or_ge a m
    · exact .lf hk hk (hκ _ _ (.here hk) (.here hk) (.nd a1 a2 a3))
    · exact .nd hk (ih1 fun w w' h h' => hκ w w' (.l hk h) (.l hk h')) (ih2 fun w w' h h' => hκ w w' (.r hk h) (.r hk h'))

/-! ## 初めて違うところ -/

/-- `b` と `c` は、添字が `i` より大きい節の文脈 `C` を共有し、そこで `w` と `v` に分かれる -/
inductive Sp (i : Nat) (w v : T) : (T → T) → T → T → Prop
  | nil : Sp i w v id w v
  | c1 {a C s s' t t'} : i < a → Sp i w v C s s' → Sp i w v (fun x => P a (C x) Z) (P a s t) (P a s' t')
  | c2 {a s C t t'} : i < a → Sp i w v C t t' → Sp i w v (fun x => P a s (C x)) (P a s t) (P a s t')

namespace Sp

variable {C : T → T}

theorem flip (h : Sp i w v C b c) : Sp i v w C c b := by
  induction h with
  | nil => exact .nil
  | c1 h _ ih => exact .c1 h ih
  | c2 h _ ih => exact .c2 h ih

theorem self (h : Sp i w v C b c) (w v : T) : Sp i w v C (C w) (C v) := by
  induction h with
  | nil => exact .nil
  | c1 h _ ih => exact .c1 h ih
  | c2 h _ ih => exact .c2 h ih

theorem df (h : Sp i w v C b c) (hn : n ≤ i + 1) (hr : ∀ u, Lf n (C Z) u → ρ u = ρ' u) (hD : Df n ρ ρ' w v) :
    Df n ρ ρ' b c := by
  induction h with
  | nil => exact hD
  | c1 h _ ih => exact .c1 (Nat.le_trans hn h) (ih fun u hu => hr u (.l (Nat.le_trans hn h) hu))
  | c2 h _ ih =>
    have h := Nat.le_trans hn h
    exact .c2 h (fun u hu => hr u (.l h hu)) (ih fun u hu => hr u (.r h hu))

theorem pre (h : Sp i w v C b c) (e : ins i (C Z) u = some r) : ins i b u = some r := by
  induction h generalizing r with
  | nil => nomatch e
  | c1 h _ ih =>
    obtain ⟨r', h1, rfl⟩ | ⟨_, r', h1, rfl⟩ := ins_cases h e
    · exact ins_l h (ih h1)
    · nomatch h1
  | c2 h _ ih =>
    obtain ⟨r', h1, rfl⟩ | ⟨h1, r', h2, rfl⟩ := ins_cases h e
    · exact ins_l h h1
    · exact ins_r h h1 (ih h2)

theorem hole (h : Sp i w v C b c) (e : ins i (C Z) u = none) (hw : Lf (i + 1) w w) (hu : u ≤ w) :
    ins i b u = some (C u) := by
  induction h with
  | nil => obtain ⟨_, _, _, rfl, h⟩ := hw.idx; rw [ins_leaf (Nat.le_of_lt_succ h), ite_eq_left hu]; rfl
  | c1 h _ ih => exact ins_l h (ih ((ins_none_iff h).1 e).1)
  | c2 h _ ih => exact ins_r h ((ins_none_iff h).1 e).1 (ih ((ins_none_iff h).1 e).2)

theorem lf (h : Sp i w v C b c) (hn : n ≤ i + 1) : Lf n (C Z) u ∨ Lf n w u → Lf n b u := by
  induction h with
  | nil => exact Or.rec nofun id
  | c1 h _ ih =>
    refine fun h' => .l (Nat.le_trans hn h) (ih (h'.imp (fun h' => ?_) id))
    rcases h' with h' | ⟨_, h'⟩ | ⟨_, h'⟩
    · exfalso; omega
    · exact h'
    · nomatch h'
  | c2 h _ ih =>
    rintro ((h' | ⟨_, h'⟩ | ⟨_, h'⟩) | h')
    · exfalso; omega
    · exact .l ‹_› h'
    · exact .r ‹_› (ih (.inl h'))
    · exact .r (Nat.le_trans hn h) (ih (.inr h'))

theorem lfC (h : Sp i w v C b c) (hn : n ≤ i + 1) : Lf n (C x) u → Lf n (C Z) u ∨ Lf n x u := by
  induction h with
  | nil => exact .inr
  | c1 h _ ih =>
    rintro (h' | ⟨h1, h'⟩ | ⟨_, h'⟩)
    · exfalso; omega
    · exact (ih h').imp (.l h1) id
    · nomatch h'
  | c2 h _ ih =>
    rintro (h' | ⟨h1, h'⟩ | ⟨h1, h'⟩)
    · exfalso; omega
    · exact .inl (.l h1 h')
    · exact (ih h').imp (.r h1) id

theorem sizeC (h : Sp i w v C b c) : size (C x) = size (C Z) + size x := by
  induction h with
  | nil => simp [size]
  | c1 _ _ ih | c2 _ _ ih => simp only [size, ih]; omega

theorem size_le (h : Sp i w v C b c) : size (C Z) + size w ≤ size b := by
  induction h with
  | nil => simp [size]
  | c1 _ _ ih | c2 _ _ ih => simp only [size]; omega

theorem rel (h : Sp i w v C b c) (hn : n ≤ i + 1) (hr : ∀ u, Lf n (C Z) u → ρ u = ρ' u) (hD : Rel n ρ ρ' w v) :
    Rel n ρ ρ' (C w) (C v) := by
  induction h with
  | nil => exact hD
  | c1 h _ ih => exact .nd (Nat.le_trans hn h) (ih fun u hu => hr u (.l (Nat.le_trans hn h) hu)) .z
  | c2 h _ ih =>
    have h := Nat.le_trans hn h
    exact .nd h (.refl fun u hu => hr u (.l h hu)) (ih fun u hu => hr u (.r h hu))

/-- 共通の部分で打ち切った結果が `b` なら、そこに `u` がある -/
theorem mem (h : Sp i w v C b c) (hu : u ≠ Z) (e : ins i (C Z) u = some b) : Lf (i + 1) (C Z) u := by
  induction h with
  | nil => nomatch e
  | c1 h _ ih =>
    obtain ⟨_, h1, e⟩ | ⟨_, _, h1, _⟩ := ins_cases h e
    · injection e with _ e _; subst e; exact .l h (ih h1)
    · nomatch h1
  | c2 h _ ih =>
    obtain ⟨_, h1, e⟩ | ⟨_, _, h1, e⟩ := ins_cases h e
    · injection e with _ e _
      subst e
      have h2 := lst_ins h1
      exact .l h (h2 ▸ lst_Lf.resolve_left fun h => hu (h2.trans h))
    · injection e with _ _ e; subst e; exact .r h (ih h1)

end Sp

/-- 分かれ目は、葉どうしか、右のほうが高い節か -/
theorem Df.split (hn : n ≤ i + 1) (h : Df n ρ ρ' b c) : ∃ C w v, Sp i w v C b c ∧
    (∀ u, Lf n (C Z) u → ρ u = ρ' u) ∧ v ≠ Z ∧
      (Lf (i + 1) w w ∧ Lf (i + 1) v v ∧ Df n ρ ρ' w v ∨ ∀ κ κ', Df (i + 1) κ κ' w v) := by
  have hZ : ∀ {p : Prop} {u}, Lf n Z u → p := nofun
  induction h with
  | z => exact ⟨id, _, _, .nil, fun _ => hZ, nofun, .inr fun _ _ => .z⟩
  | lf h1 h2 h3 h4 =>
    exact ⟨id, _, _, .nil, fun _ => hZ, nofun, .inl ⟨.here (by omega), .here (by omega), .lf h1 h2 h3 h4⟩⟩
  | @ix a _ _ a' _ _ h1 h2 =>
    refine ⟨id, _, _, .nil, fun _ => hZ, nofun, ?_⟩
    obtain h | h := Nat.lt_or_ge i a'
    · exact .inr fun _ _ => .ix h1 h
    · exact .inl ⟨.here (by omega), .here (by omega), .ix h1 h2⟩
  | @c1 a _ _ _ _ h1 h2 ih =>
    obtain h | h := Nat.lt_or_ge i a
    · obtain ⟨C, w, v, h3, h4, h5⟩ := ih
      refine ⟨_, w, v, .c1 h h3, fun u hu => ?_, h5⟩
      rcases hu with h' | ⟨_, h'⟩ | ⟨_, h'⟩
      · exfalso; omega
      · exact h4 _ h'
      · exact hZ h'
    · exact ⟨id, _, _, .nil, fun _ => hZ, nofun, .inl ⟨.here (by omega), .here (by omega), .c1 h1 h2⟩⟩
  | @c2 a _ _ _ h1 h2 h3 ih =>
    obtain h | h := Nat.lt_or_ge i a
    · obtain ⟨C, w, v, h3, h4, h5⟩ := ih
      refine ⟨_, w, v, .c2 h h3, fun u hu => ?_, h5⟩
      rcases hu with h' | ⟨_, h'⟩ | ⟨_, h'⟩
      · exfalso; omega
      · exact h2 _ h'
      · exact h4 _ h'
    · exact ⟨id, _, _, .nil, fun _ => hZ, nofun, .inl ⟨.here (by omega), .here (by omega), .c2 h1 h2 h3⟩⟩

/-! ## 打ち切った項の標準形 -/

theorem Lf.fw (h : Lf (i + 1) b u) : ∃ C, Fw (i + 1) Tt C b u ∧ u < M i := by
  induction h with
  | here h => exact ⟨id, .nil, .inl h⟩
  | l h _ ih => exact ih.imp' (fun (C : T → T) x => P _ (C x) Z) fun _ => .imp (.c1 h fun _ => trivial) id
  | r h _ ih => exact ih.imp' (fun (C : T → T) x => P _ _ (C x)) fun _ => .imp (.c2 h) id

theorem ins_fw (e : ins i b u = some r) : ∃ C w, Fw (i + 1) Tt C b w ∧ w < M i ∧ u ≤ w ∧ r = C u := by
  induction b generalizing r with
  | Z => nomatch e
  | P k x y ihx ihy =>
    obtain hk | hk := Nat.lt_or_ge i k
    · obtain ⟨r', h, rfl⟩ | ⟨_, r', h, rfl⟩ := ins_cases hk e
      · obtain ⟨C, w, h1, h2, h3, rfl⟩ := ihx h
        exact ⟨_, w, .c1 hk (fun _ => trivial) h1, h2, h3, rfl⟩
      · obtain ⟨C, w, h1, h2, h3, rfl⟩ := ihy h
        exact ⟨_, w, .c2 hk h1, h2, h3, rfl⟩
    · rw [ins_leaf hk] at e
      split at e
      · cases e; exact ⟨id, _, .nil, .inl (Nat.lt_succ_of_le hk), ‹_›, rfl⟩
      · nomatch e

theorem cut_nf {C : T → T} (hC : Fw (i + 1) Tt C b w) (hN : isNF b) (hu : isNF u) (h : u ≤ w) (hw : w < M i) :
    isNF (C u) := by
  induction hC with
  | nil => exact hu
  | @c1 a C x y _ ha _ hC ih =>
    have hN' : isNF (P a x Z) := ⟨hN.1, trivial, trivial, hN.2.2.2⟩
    have hM := le_lt h hw
    have hx {e} (h : e ≤ x) : e ≤ C (M i) := le_le h (.inl (hC.lt hw))
    obtain h' | h' := hC.le h
    · exact Node hN' (ih hN.1 h hw) h' (fun γ _ e h1 h2 =>
        Q.cx hC (.gt _) (.triv (lt_le hM (ge_P ha))) .j .top e h1 (hx h2)) fun m hm r hr e h1 h2 =>
          hi hC hM (Nat.le_of_lt ha) m hm r hr e h1 (hx h2)
    · exact (h' ▸ hN' : isNF (P a (C u) Z))
  | c2 _ hC ih =>
    have := ih hN.2.1 h hw
    exact ⟨hN.1, this, lt_self this (le_lt (hC.le h) hN.2.2.1), hN.2.2.2⟩

/-- 初めて `u` 以上の葉が出るところまで打ち切っても、`u` は閉じている -/
theorem closed {C : T → T} (hN : isNF (P i b Z)) (hu : Lf (i + 1) b u) (hC : Fw (i + 1) Tt C b w) (hw : w < M i) :
    J i (C u < ·) u := by
  obtain h0 | h0 := total u (P i Z Z)
  · exact triv h0
  obtain ⟨C0, hF, hu⟩ := hu.fw
  refine chain (hF.nf hN.1) hu (J_leaf hN.2.2.2.2 hF hu) fun {x y C' κ} _ _ hs _ hx hF' hκ hL => ⟨?_, id⟩
  refine (total b (C' (M i))).resolve_right fun h => ?_
  have hb := hC.lt hw
  obtain ⟨κ1, h1, h2, _, h3⟩ := (hC.at u).btw (.inl hL) (le_le h (.inl hb))
  have h3 := h3 (le_lt h hb)
  have h4 := hF'.disj (L' := Tt) h1.low (le_le h0 h2) h3
  obtain ⟨κ2, h5, h6, _, h7⟩ := (hC.at κ1).btw h4 (.inl (T.trans (lt_le (hF'.lt hκ) h) hb))
  have h7 := h7 (T.trans (lt_le (hF'.lt hκ) h) hb)
  have h8 := ((G_at h7).1 (G_iff.1 hx _ _ h5 h7 hb) trivial).1 (le_le h0 (le_le h2 h6))
  have h9 : κ2 = u := (le_le h2 h6).elim (absurd_le · h8) Eq.symm
  have := h5.size_le
  subst h9; omega

theorem ins_nf (hN : isNF (P i b Z)) (hu : Lf (i + 1) b u) (e : ins i b u = some r) : isNF (P i r Z) := by
  obtain ⟨C, w, hC, hw, h, rfl⟩ := ins_fw e
  obtain ⟨_, hF, _⟩ := hu.fw
  obtain h' | h' := hC.le h
  · have hx {e} (h : e ≤ b) : e ≤ C (M i) := le_le h (.inl (hC.lt hw))
    exact Node hN (cut_nf hC hN.1 (hF.nf hN.1) h hw) h' (fun γ hγ e h1 h2 =>
      hC.at.tf .refl .top (mono_β (fun _ => le_lt hγ) (closed hN hu hC hw)) e h1 (hx h2)) fun m hm r hr e h1 h2 =>
        hi hC (le_lt h hw) .refl m hm r hr e h1 (hx h2)
  · rw [h']; exact hN

/-- `y` のうち引数が `b` より大きい添字 `i` の項をたどると、葉はすべて `w` 未満 -/
inductive V (i : Nat) (b w : T) : T → Prop
  | z : V i b w Z
  | p {a s t} : (a = i → b < s → ∀ v, Lf (i + 1) s v → v < w) → (a = i → b < s → ∀ v, Lf (i + 1) s v → V i b w v) →
      V i b w t → V i b w (P a s t)

theorem V.of (hw : P i Z Z ≤ w) : ∀ {y}, isNF y → I i (b < ·) (· < w) y → y < M i → V i b w y
  | Z, _, _, _ => .z
  | P a s t, hN, h, hy => by
    have key : a = i → b < s → ∀ v, Lf (i + 1) s v → v < w ∧ isNF v ∧ I i (b < ·) (· < w) v ∧ v < M i ∧ size v ≤ size s := by
      intro ha hs v hv
      obtain ⟨C, hF, hv⟩ := hv.fw
      have := (G_at hv).1 (G_iff.1 (h.2 ha trivial).2.1 _ _ hF hv (T.trans hs (hF.lt hv))) trivial
      exact ⟨(total v (P i Z Z)).elim (lt_le · hw) this.1, hF.nf hN.1, this.2, hv, hF.size_le⟩
    refine .p (fun h1 h2 v hv => (key h1 h2 v hv).1) (fun h1 h2 v hv => ?_) ?_
    · have ⟨_, h3, h4, h5, h6⟩ := key h1 h2 v hv
      exact V.of hw h3 h4 h5
    · refine V.of hw hN.2.1 ?_ (T.trans hN.2.2.1 hy)
      obtain rfl | ha := Nat.lt_or_eq_of_le (P_M.1 hy) |>.symm
      · exact G_mono (fun _ => id) (fun _ _ _ => trivial) (fun _ _ h _ => h) (fun _ _ => id) (h.2 rfl trivial).2.2
      · exact triv (T.trans hN.2.2.1 (.inl ha))
termination_by y => size y
decreasing_by all_goals simp only [size]; omega

theorem V.leaf (hN : isNF (P i b Z)) (hw : Lf (i + 1) b w) : V i b w w := by
  obtain ⟨C, hF, hw⟩ := hw.fw
  have h := ((G_at hw).1 (G_iff.1 hN.2.2.2.2 _ _ hF hw trivial) trivial).2
  obtain h0 | h0 := total w (P i Z Z)
  · have hn := hF.nf hN.1
    clear h hF hN hw
    suffices ∀ y, isNF y → y < P i Z Z → V i b w y from this w hn h0
    intro y
    induction y with
    | Z => exact fun _ _ => .z
    | P a s t _ ih => exact fun h h' => .p (nq (idx_lt h') ·.symm) (nq (idx_lt h') ·.symm) (ih h.2.1 (T.trans h.2.2.1 h'))
  · exact .of h0 (hF.nf hN.1) h hw

theorem V.mono {s' : T} (h : V i b w (P k s Z)) (hs : b < s' → b < s) (hl : ∀ v, Lf (i + 1) s' v → Lf (i + 1) s v) :
    V i b w (P k s' Z) := by
  cases h with
  | p h1 h2 _ => exact .p (fun e h v hv => h1 e (hs h) v (hl v hv)) (fun e h v hv => h2 e (hs h) v (hl v hv)) .z

/-! ## 写像 -/

/-- `a + b` -/
def ad (a : Tm) : Tm → Tm
  | .zero => a
  | b => .plus a b

mutual

/-- 添字が `n` 未満の部分の値を `ρ` として、`x` の値 -/
def E (N n : Nat) (ρ : T → Tm) : T → Tm
  | Z => .zero
  | P k b c => if k < n then ρ (P k b c) else ad (g N n ρ k b) (E N n ρ c)
termination_by x => (size x, 0)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp only [size]; omega)
  · exact Prod.Lex.left _ _ (by simp only [size]; omega)

/-- `P i b Z` の値。`b` の葉 `u` は、初めて `u` 以上の葉が出るところで `b` を打ち切って `u` を置いた項の値に替える -/
def g (N n : Nat) (ρ : T → Tm) (i : Nat) (b : T) : Tm :=
  let κ : T → Tm := fun u => match ins i b u with
    | some r => if _h : size r < size b then g N n ρ i r else .M (i + 1)
    | none => .M (i + 1)
  let π : Tm := .Xi (i + 1) (ad (.M (N + 3 + 2 * (N - i))) (E N (i + 1) κ b))
  if ins i b (lst i b) = some b then .Psi π (ad (.M (N + 4 + 2 * (N - i))) (E N n ρ (lst i b))) else π
termination_by (size b, 1)
decreasing_by
  · exact Prod.Lex.left _ _ _h
  · exact Prod.Lex.right _ Nat.zero_lt_one
  · obtain h | h := Nat.lt_or_eq_of_le (lst_size (i := i) (x := b))
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ Nat.zero_lt_one

end

/-- `b` の葉 `u` の代わりの値 -/
def K (N n : Nat) (ρ : T → Tm) (i : Nat) (b u : T) : Tm := match ins i b u with
  | some r => if size r < size b then g N n ρ i r else .M (i + 1)
  | none => .M (i + 1)

/-- `b` を写した崩壊先の引数 -/
def dd (N n : Nat) (ρ : T → Tm) (i : Nat) (b : T) : Tm :=
  ad (.M (N + 3 + 2 * (N - i))) (E N (i + 1) (K N n ρ i b) b)

theorem E_Z : E N n ρ Z = .zero := by rw [E]

theorem E_leaf (h : k < n) : E N n ρ (P k b c) = ρ (P k b c) := by rw [E, ite_eq_left h]

theorem E_node (h : n ≤ k) : E N n ρ (P k b c) = ad (g N n ρ k b) (E N n ρ c) := by
  rw [E, ite_eq_right (Nat.not_lt_of_le h)]

theorem E_one (h : n ≤ k) : E N n ρ (P k b Z) = g N n ρ k b := by rw [E_node h, E_Z]; rfl

theorem g_eq : g N n ρ i b = if ins i b (lst i b) = some b then
    .Psi (.Xi (i + 1) (dd N n ρ i b)) (ad (.M (N + 4 + 2 * (N - i))) (E N n ρ (lst i b)))
    else .Xi (i + 1) (dd N n ρ i b) := by
  rw [g]; rfl

theorem g_psi (h : ins i b (lst i b) = some b) : g N n ρ i b =
    .Psi (.Xi (i + 1) (dd N n ρ i b)) (ad (.M (N + 4 + 2 * (N - i))) (E N n ρ (lst i b))) := by
  rw [g_eq, ite_eq_left h]

theorem g_xi (h : ins i b (lst i b) ≠ some b) : g N n ρ i b = .Xi (i + 1) (dd N n ρ i b) := by
  rw [g_eq, ite_eq_right h]

theorem K_g (h : ins i b u = some r) (h' : size r < size b) : K N n ρ i b u = g N n ρ i r := by
  rw [K, h]; exact ite_eq_left h'

theorem K_M (h : ins i b u = some b) : K N n ρ i b u = .M (i + 1) := by
  rw [K, h]; exact ite_eq_right (Nat.lt_irrefl _)

/-- `K` の値は `g` の値か `M` -/
theorem K_cases (h : Lf (i + 1) b u) : (∃ r, ins i b u = some r ∧ size r < size b ∧ K N n ρ i b u = g N n ρ i r) ∨
    ins i b u = some b ∧ K N n ρ i b u = .M (i + 1) := by
  obtain ⟨r, e⟩ := ins_self h
  obtain h' | rfl := ins_size h e
  · exact .inl ⟨r, e, h', K_g e h'⟩
  · exact .inr ⟨e, K_M e⟩

/-! ## 新しい ocf-mahlo の側の補題 -/

open MahloOCF (isPrincipal summands cmpP cmpList fr kTerm baseOf)

variable {a a' d d' γ δ : Tm} {e f : Tm}

theorem summands_ad (h : isPrincipal a = true) : summands (ad a e) = a :: summands e := by
  cases e <;> first | exact MahloOCF.summands_principal h | rfl

theorem lt_ad1 (ha : isPrincipal a = true) (ha' : isPrincipal a' = true) (h : Lt a a') : Lt (ad a e) (ad a' f) := by
  rw [MahloOCF.lt_principal_iff ha ha'] at h
  unfold Lt
  rw [MahloOCF.cmp_eq, summands_ad ha, summands_ad ha', MahloOCF.cmpList_cons_cons_ne _ _ (by rw [h]; nofun), h]

theorem lt_ad2 (ha : isPrincipal a = true) (h : Lt e f) : Lt (ad a e) (ad a f) := by
  unfold Lt at *
  rwa [MahloOCF.cmp_eq, summands_ad ha, summands_ad ha, MahloOCF.cmpList_cons_cons_eq _ _ (MahloOCF.cmpP_self a),
    ← MahloOCF.cmp_eq]

theorem lev_ad : lev (ad a e) = lev a := by cases e <;> rfl

theorem inC_ad : inC (ad a e) γ δ = true ↔ inC a γ δ = true ∧ inC e γ δ = true := by
  cases e <;> simp only [ad, MahloOCF.inC_plus, Bool.and_eq_true, MahloOCF.inC_zero, and_true]

theorem fr_ad {R w : Tm} (h : w ∈ fr R a ∨ w ∈ fr R e) : w ∈ fr R (ad a e) := by
  cases e <;> first
    | exact h.elim MahloOCF.fr_mem_plus_l MahloOCF.fr_mem_plus_r
    | exact h.elim id nofun

theorem wnf_ad (ha : WNF a) (hp : isPrincipal a = true) (he : WNF e) (h : Lt e a ∨ ∃ f, e = ad a f) :
    WNF (ad a e) := by
  by_cases h0 : e = .zero
  · subst h0; exact ha
  have : ad a e = .plus a e := by cases e <;> first | rfl | exact absurd rfl h0
  rw [this]
  refine .mk_plus ha he hp h0 fun b rest hb => ?_
  have hb' := (MahloOCF.summands_WNF _ he b (by rw [hb]; exact .head _)).2
  rw [MahloOCF.cmp_principal hb' hp]
  obtain h | ⟨f, rfl⟩ := h
  · unfold Lt at h
    rw [MahloOCF.cmp_eq, hb, MahloOCF.summands_principal hp] at h
    obtain h | h := MahloOCF.cmpList_lt_cases h
    · rw [h]; nofun
    · rw [h.1]; nofun
  · rw [summands_ad hp] at hb
    injection hb with h _
    rw [← h, MahloOCF.cmpP_self]; nofun

/-- 階が `δ` より低い標準形は、どの段でも `C` に入る -/
theorem inC_of_lev : ∀ {e : Tm}, WNF e → lev e < lev δ → inC e γ δ = true
  | .zero, _, _ => MahloOCF.inC_zero _ _
  | .M _, _, _ => MahloOCF.inC_M _ _ _
  | .plus a b, h, hl => by
    have ⟨h1, h2, _, h4⟩ := h.plus
    rw [MahloOCF.inC_plus, inC_of_lev h1 hl, inC_of_lev h2 ?_]; rfl
    cases hb : summands b with
    | nil => exact absurd hb (MahloOCF.summands_ne_nil h4)
    | cons c _ =>
      rw [← MahloOCF.lev_head hb]
      exact Nat.lt_of_le_of_lt (MahloOCF.lev_le_of_cmp_ne_gt (h.plus_head hb)) hl
  | .Om a, h, hl => by
    rw [MahloOCF.inC_om]
    exact inC_of_lev h.om.1 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hl)
  | .Xi _ _, _, hl => MahloOCF.inC_xi_iff.2 (.inl (MahloOCF.lt_of_lev_lt' hl))
  | .Psi _ _, _, hl => MahloOCF.inC_psi_iff.2 (.inl (MahloOCF.lt_of_lev_lt' hl))

/-- 階 `i + 1` の `Ξ` か、それを崩壊先とする `Ψ` -/
def Nd (i : Nat) (e : Tm) : Prop := (∃ d, e = .Xi (i + 1) d) ∨ ∃ d a, e = .Psi (.Xi (i + 1) d) a

namespace Nd

theorem prin (h : Nd i e) : isPrincipal e = true := by obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h <;> rfl
theorem lev (h : Nd i e) : lev e = i + 1 := by obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h <;> rfl
theorem ne (h : Nd i e) : e ≠ .zero := by obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h <;> nofun

theorem cmpP_M (h : Nd i e) : cmpP (.M i) e = .lt ∧ cmpP e (.M i) = .gt := by
  obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h
  · exact MahloOCF.cmpP_M_xi rfl
  · exact MahloOCF.cmpP_M_psi rfl

theorem M_lt (h : Nd i e) (hn : n ≤ i) : Lt (.M n) e := by
  obtain hn | rfl := Nat.lt_or_eq_of_le hn
  · exact MahloOCF.lt_of_lev_lt' (by rw [h.lev]; exact Nat.succ_lt_succ hn)
  · exact (MahloOCF.lt_principal_iff rfl h.prin).2 h.cmpP_M.1

theorem not_lt_M (h : Nd i e) (hn : n ≤ i) : ¬ Lt e (.M n) := by
  rw [MahloOCF.lt_principal_iff h.prin rfl]
  obtain hn | rfl := Nat.lt_or_eq_of_le hn
  · rw [MahloOCF.cmpP_of_lev_gt (by rw [h.lev]; exact Nat.succ_lt_succ hn)]; nofun
  · rw [h.cmpP_M.2]; nofun

theorem inC (h : Nd i e) (hl : Lt e δ) : inC e γ δ = true :=
  MahloOCF.inC_of_lt_node (h.imp (fun ⟨d, h⟩ => ⟨_, d, h⟩) fun ⟨_, a, h⟩ => ⟨_, a, h⟩) hl

theorem fr (h : Nd i e) {R : Tm} (hl : Lt e R) : e ∈ fr R e := by
  obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h
  · exact MahloOCF.fr_mem_xi_self hl
  · exact MahloOCF.fr_mem_psi_self hl

end Nd

theorem g_nd : Nd i (g N n ρ i b) := by
  rw [g_eq]; split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem lev_dd : lev (dd N n ρ i b) = N + 4 + 2 * (N - i) := by rw [dd, lev_ad]; simp only [lev]; omega

/-- `x` の値の階 -/
theorem lev_E (hn : n ≤ N + 1) (hx : top x ≤ N + 1) (h : Ok n ρ (Lf n x)) : lev (E N n ρ x) ≤ N + 2 := by
  cases x with
  | Z => rw [E_Z]; exact Nat.zero_le _
  | P k b c =>
    obtain hk | hk := Nat.lt_or_ge k n
    · rw [E_leaf hk]
      obtain h | h := h.top (.here hk)
      · have := MahloOCF.lev_le_of_lt_gen h
        simp only [lev] at this; omega
      · rw [h]; simp only [lev]; omega
    · rw [E_node hk, lev_ad, g_nd.lev]
      simp only [top, Nat.max_le] at hx; omega

/-! ## `C` に入ることと、部分としての現れ -/

/-- 葉の値が `C` に入り、`γ` が中の引数より大きければ、値も `C` に入る -/
theorem inC_E {x : T} {n ρ} (hx : top x ≤ N + 1) (hl : ∀ u, Lf n x u → inC (ρ u) γ δ = true)
    (hγ : n ≤ N → N + 5 + 2 * (N - n) < lev γ) : inC (E N n ρ x) γ δ = true := by
  induction hs : size x using Nat.strongRecOn generalizing x n ρ with
  | ind s IH =>
  subst hs
  cases x with
  | Z => rw [E_Z]; exact MahloOCF.inC_zero _ _
  | P k b c =>
  simp only [size] at IH
  simp only [top, Nat.max_le] at hx
  obtain hk | hk := Nat.lt_or_ge k n
  · rw [E_leaf hk]; exact hl _ (.here hk)
  rw [E_node hk, inC_ad]
  have hkN : k ≤ N := by omega
  have hγ' := hγ (by omega)
  refine ⟨?_, IH _ (by omega) hx.2.2 (fun u hu => hl u (.r hk hu)) hγ rfl⟩
  have hd : inC (dd N n ρ k b) γ δ = true ∧ Lt (dd N n ρ k b) γ := by
    refine ⟨inC_ad.2 ⟨MahloOCF.inC_M _ _ _, IH _ (by omega) hx.2.1 (fun u hu => ?_) (fun _ => by omega) rfl⟩,
      MahloOCF.lt_of_lev_lt' (by rw [lev_dd]; omega)⟩
    obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := K_cases (N := N) (n := n) (ρ := ρ) hu
    · rw [h3, ← E_one hk]
      refine IH (size (P k r Z)) (by simp only [size]; omega) ?_ (fun v hv => ?_) hγ rfl
      · have := ins_top h1 hu.top
        simp only [top, Nat.max_le]
        exact ⟨by omega, by omega, Nat.zero_le _⟩
      · obtain hv | ⟨_, hv⟩ | ⟨_, hv⟩ := hv
        · exfalso; omega
        · exact hl v (.l hk ((ins_Lf h1 (by omega) hv).elim id (hu.trans (by omega))))
        · nomatch hv
    · rw [h3]; exact MahloOCF.inC_M _ _ _
  rw [g_eq]
  split
  · refine MahloOCF.inC_psi_iff.2 (.inr ⟨MahloOCF.inC_xi_iff.2 (.inr hd), inC_ad.2 ⟨MahloOCF.inC_M _ _ _, ?_⟩,
      MahloOCF.lt_of_lev_lt' (by rw [lev_ad]; simp only [lev]; omega)⟩)
    have hs := lst_size (i := k) (x := b)
    obtain h0 | h0 := lst_Lf (i := k) (x := b)
    · rw [h0, E_Z]; exact MahloOCF.inC_zero _ _
    · exact IH _ (by omega) (Nat.le_trans h0.top hx.2.1) (fun u hu => hl u (.l hk (h0.trans (by omega) hu))) hγ rfl
  · exact MahloOCF.inC_xi_iff.2 (.inr hd)

/-- `v ∈ fr R' w`、`w ∈ fr R x` で `R'` が `R` より低いなら `v ∈ fr R' x` -/
theorem fr_trans {R R' v w : Tm} (h : ∀ z, Lt z R' → Lt z R) (hv : v ∈ fr R' w) : ∀ {x : Tm}, w ∈ fr R x → v ∈ fr R' x
  | .zero, h' | .M _, h' => by simp [fr] at h'
  | .plus a b, h' => by
    rw [fr, List.mem_append] at h'
    exact h'.elim (fun h' => MahloOCF.fr_mem_plus_l (fr_trans h hv h')) fun h' => MahloOCF.fr_mem_plus_r (fr_trans h hv h')
  | .Om a, h' => by rw [fr] at h'; exact MahloOCF.fr_mem_om (fr_trans h hv h')
  | .Xi m a, h' => by
    rw [fr] at h'
    split at h'
    · rw [List.mem_singleton] at h'; exact h' ▸ hv
    · exact MahloOCF.fr_mem_xi (fun h' => ‹¬ _› (h _ h')) (fr_trans h hv h')
  | .Psi p a, h' => by
    rw [fr] at h'
    split at h'
    · rw [List.mem_singleton] at h'; exact h' ▸ hv
    · rw [List.mem_append] at h'
      exact h'.elim (fun h' => MahloOCF.fr_mem_psi_p (fun h' => ‹¬ _› (h _ h')) (fr_trans h hv h'))
        fun h' => MahloOCF.fr_mem_psi_a (fun h' => ‹¬ _› (h _ h')) (fr_trans h hv h')

/-- 葉の値は、値の部分として現れる -/
theorem fr_E {x : T} {n ρ u j} (h : Lf n x u) (hu : Nd j (ρ u)) (hM : Lt (ρ u) (.M n)) :
    ρ u ∈ fr (.M n) (E N n ρ x) := by
  induction hs : size x using Nat.strongRecOn generalizing x n ρ u j with
  | ind s IH =>
  subst hs
  obtain hk | @⟨k, b, c, _, hk, h⟩ | ⟨hk, h⟩ := h
  · rw [E_leaf hk]; exact hu.fr hM
  · simp only [size] at IH
    rw [E_node hk]
    refine fr_ad (.inl ?_)
    obtain ⟨w, hw, hwu⟩ := h.split (i := k + 1) (by omega)
    have hlow z (hz : Lt z (.M n)) : Lt z (.M (k + 1)) := by
      have := MahloOCF.lev_le_of_lt_gen hz
      exact MahloOCF.lt_of_lev_lt' (by simp only [lev] at *; omega)
    have hπ (h' : K N n ρ k b w ∈ fr (.M (k + 1)) (E N (k + 1) (K N n ρ k b) b)) (h2 : ρ u ∈ fr (.M n) (K N n ρ k b w)) :
        ρ u ∈ fr (.M n) (.Xi (k + 1) (dd N n ρ k b)) :=
      MahloOCF.fr_mem_xi (Nd.not_lt_M (.inl ⟨_, rfl⟩) hk) (fr_ad (.inr (fr_trans hlow h2 h')))
    obtain ⟨r, h1, h2, h3⟩ | ⟨h1, _⟩ := K_cases (N := N) (n := n) (ρ := ρ) hw
    · have h4 : ρ u ∈ fr (.M n) (g N n ρ k r) := by
        rw [← E_one hk]
        exact IH (size (P k r Z)) (by simp only [size]; omega) (.l hk ((ins_mem h1 hw.self).trans (by omega) hwu)) hu hM rfl
      have h5 : Nd k (K N n ρ k b w) := h3 ▸ g_nd
      have := hπ (IH _ (by omega) hw h5 (MahloOCF.lt_of_lev_lt' (by rw [h5.lev]; exact Nat.lt_succ_self _)) rfl) (h3 ▸ h4)
      rw [g_eq]
      split
      · exact MahloOCF.fr_mem_psi_p (Nd.not_lt_M (.inr ⟨_, _, rfl⟩) hk) this
      · exact this
    · have h1' := lst_ins h1
      rw [g_psi (h1' ▸ h1)]
      have := hw.size
      exact MahloOCF.fr_mem_psi_a (Nd.not_lt_M (.inr ⟨_, _, rfl⟩) hk) (fr_ad (.inr (h1' ▸ IH _ (by omega) hwu hu hM rfl)))
  · rw [E_node hk]; exact fr_ad (.inr (IH _ (by simp only [size]; omega) h hu hM rfl))

/-! ## 帰納法の仮定 -/

/-- `x` が標準形で、添字は `N` 以下、葉の値も条件を満たすこと -/
structure Ex (N n : Nat) (ρ : T → Tm) (x : T) : Prop where
  nf : isNF x
  top : top x ≤ N + 1
  ok : Ok n ρ (Lf n x)

/-- `P i b Z` についての同じ条件 -/
structure In (N n : Nat) (ρ : T → Tm) (i : Nat) (b : T) : Prop where
  hn : n ≤ i
  nf : isNF (P i b Z)
  hi : i ≤ N
  top : T.top b ≤ N + 1
  ok : Ok n ρ (Lf n b)

theorem Ex.left (h : Ex N n ρ (P k b c)) (hk : n ≤ k) : In N n ρ k b := by
  have ⟨h1, h2, h3⟩ := h
  simp only [T.top, Nat.max_le] at h2
  exact ⟨hk, ⟨h1.1, trivial, trivial, h1.2.2.2⟩, by omega, h2.2.1, h3.sub fun _ hu => .l hk hu⟩

theorem Ex.right (h : Ex N n ρ (P k b c)) (hk : n ≤ k) : Ex N n ρ c := by
  have ⟨h1, h2, h3⟩ := h
  simp only [T.top, Nat.max_le] at h2
  exact ⟨h1.2.1, h2.2.2, h3.sub fun _ hu => .r hk hu⟩

theorem In.ex (h : In N n ρ i b) : Ex N n ρ (P i b Z) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, by simp only [T.top, Nat.max_le]; exact ⟨by omega, h4, Nat.zero_le _⟩, h5.sub fun u hu => ?_⟩
  obtain hv | ⟨_, hv⟩ | ⟨_, hv⟩ := hu
  · exfalso; omega
  · exact hv
  · nomatch hv

theorem In.lf (h : In N n ρ i b) (hu : Lf (i + 1) b u) (h' : Lf n u v) : Lf n b v :=
  hu.trans (Nat.le_succ_of_le h.hn) h'

theorem In.lfr (h : In N n ρ i b) (hu : Lf (i + 1) b u) (e : ins i b u = some r) (h' : Lf n r v) : Lf n b v :=
  (ins_Lf e (Nat.le_succ_of_le h.hn) h').elim id (h.lf hu)

theorem In.cut (h : In N n ρ i b) (hu : Lf (i + 1) b u) (e : ins i b u = some r) : In N n ρ i r :=
  ⟨h.hn, ins_nf h.nf hu e, h.hi, Nat.le_trans (ins_top e hu.top) h.top, h.ok.sub fun _ => h.lfr hu e⟩

theorem In.leaf (h : In N n ρ i b) (hu : Lf (i + 1) b u) : Ex N n ρ u := by
  obtain ⟨_, hF, _⟩ := hu.fw
  exact ⟨hF.nf h.nf.1, Nat.le_trans hu.top h.top, h.ok.sub fun _ => h.lf hu⟩

/-- 大きさ `s` 以下の引数について、置き換えた葉の値も条件を満たすこと -/
def KK (N s : Nat) : Prop := ∀ {n ρ i b}, size b ≤ s → In N n ρ i b → Ok (i + 1) (K N n ρ i b) (Lf (i + 1) b)

theorem In.up {s : Nat} (hK : KK N s) (hs : size b ≤ s) (h : In N n ρ i b) : Ex N (i + 1) (K N n ρ i b) b :=
  ⟨h.nf.1, h.top, hK hs h⟩

/-- `E` の値は、骨格と葉の値だけで決まる -/
theorem E_rel {s : Nat} (hK : KK N s) : ∀ {x x' : T} {n ρ ρ'}, size x ≤ s + 1 → size x' ≤ s + 1 → Rel n ρ ρ' x x' →
    Ex N n ρ x → Ex N n ρ' x' → E N n ρ x = E N n ρ' x' := by
  intro x
  induction hs : size x using Nat.strongRecOn generalizing x with
  | ind s IH =>
  subst hs
  intro x' n ρ ρ' hs hs' h hx hx'
  cases h with
  | z => rw [E_Z, E_Z]
  | lf h1 h2 h3 => rw [E_leaf h1, E_leaf h2, h3]
  | @nd k b c b' c' h1 h2 h3 =>
  simp only [size] at hs hs'
  rw [E_node h1, E_node h1, IH _ (by simp only [size]; omega) rfl (by omega) (by omega) h3 (hx.right h1) (hx'.right h1)]
  congr 1
  have hb := hx.left h1
  have hb' := hx'.left h1
  have hn : n ≤ k + 1 := by omega
  have key {w w'} (hw : Lf (k + 1) b w) (hw' : Lf (k + 1) b' w') (h : Rel n ρ ρ' w w') : ∃ r r',
      ins k b w = some r ∧ ins k b' w' = some r' ∧ Rel n ρ ρ' r r' ∧ (r = b ↔ r' = b') := by
    obtain ⟨h4, _⟩ | ⟨r, r', h4, h5, h6⟩ := h2.insT hn h hb.ok hb'.ok (fun _ => id) (fun _ => hb.lf hw) (fun _ => id)
      fun _ => hb'.lf hw'
    · exact absurd h4 (ins_ne_none hw (.inr rfl))
    · refine ⟨r, r', h4, h5, h6, fun e => ?_, fun e => ?_⟩
      · subst e; exact h6.inj h2 hb'.ok (fun v => hb'.lfr hw' h5) fun _ => id
      · subst e; exact h6.symm.inj h2.symm hb.ok (fun v => hb.lfr hw h4) fun _ => id
  have hd : dd N n ρ k b = dd N n ρ' k b' := by
    refine congrArg _ (IH _ (by simp only [size]; omega) rfl (by omega) (by omega) (h2.lift hn fun w w' hw hw' h => ?_)
      (hb.up hK (by omega)) (hb'.up hK (by omega)))
    obtain ⟨r, r', h4, h5, h6, h7⟩ := key hw hw' h
    obtain h8 | rfl := ins_size hw h4
    · have h9 : size r' < size b' := (ins_size hw' h5).resolve_right fun e => by
        rw [h7.2 e] at h8; exact Nat.lt_irrefl _ h8
      rw [K_g h4 h8, K_g h5 h9, ← E_one h1, ← E_one h1]
      exact IH _ (by simp only [size]; omega) rfl (by simp only [size]; omega) (by simp only [size]; omega) (.nd h1 h6 .z)
        (hb.cut hw h4).ex (hb'.cut hw' h5).ex
    · rw [K_M h4, K_M (h7.1 rfl ▸ h5)]
  have hl := h2.lstT (i := k) hn
  have hs1 := lst_size (i := k) (x := b)
  have hs2 := lst_size (i := k) (x := b')
  obtain h0 | h0 := lst_Lf (i := k) (x := b)
  · have h0' : lst k b' = Z := by
      rw [h0] at hl; generalize lst k b' = z at hl; cases hl; rfl
    rw [g_xi (by rw [h0]; exact ins_Z_ne), g_xi (by rw [h0']; exact ins_Z_ne), hd]
  · have h0' : Lf (k + 1) b' (lst k b') := (lst_Lf (i := k) (x := b')).resolve_left fun h' => by
      obtain ⟨_, _, _, e, _⟩ := h0.idx
      rw [h', e] at hl; nomatch hl
    obtain ⟨r, r', h4, h5, h6, h7⟩ := key h0 h0' hl
    have e := IH _ (by simp only [size]; omega) rfl (by omega) (by omega) hl (hb.leaf h0) (hb'.leaf h0')
    by_cases h8 : r = b
    · rw [g_psi (h8 ▸ h4), g_psi (h7.1 h8 ▸ h5), hd, e]
    · rw [g_xi (by rw [h4]; exact fun h => h8 (Option.some.inj h)),
        g_xi (by rw [h5]; exact fun h => h8 (h7.2 (Option.some.inj h))), hd]

/-- 大きさ `s` 以下の項の値が標準形であること -/
def NN (N s : Nat) : Prop := ∀ {n ρ x}, size x ≤ s → Ex N n ρ x → WNF (E N n ρ x)

/-- 大きさ `s` 以下の項どうしで順序を保つこと -/
def PP (N s : Nat) : Prop := ∀ {n ρ ρ' x y}, size x ≤ s → size y ≤ s → Ex N n ρ x → Ex N n ρ' y → Df n ρ ρ' x y →
  Lt (E N n ρ x) (E N n ρ' y)

variable {s : Nat}

theorem In.df (h : In N n ρ i b) (hu : Lf (i + 1) b u) (hw : Lf (i + 1) b w) (hl : u < w) (e : ins i b u = some r)
    (e' : ins i b w = some z) : Df n ρ ρ r z :=
  ins_mono (Nat.le_succ_of_le h.hn) h.ok (fun _ => id) (fun _ => h.lf hu) (fun _ _ => rfl) hw.self
    (.of_lt (fun _ _ h1 h2 => h.ok.mono (h.lf hu h1) (h.lf hw h2)) hl) e e'

theorem In.le (h : In N n ρ i b) (hu : Lf (i + 1) b u) (e : ins i b u = some r) : r = b ∨ Df n ρ ρ r b :=
  ins_le (Nat.le_succ_of_le h.hn) h.ok (fun _ => id) (fun _ => h.lf hu) e

/-- 打ち切っても変わらないなら、その葉は最大 -/
theorem In.max (h : In N n ρ i b) (hu : Lf (i + 1) b u) (hw : Lf (i + 1) b w) (e : ins i b u = some b) : w ≤ u :=
  (total u w).resolve_left fun hl => by
    obtain ⟨z, e'⟩ := ins_self hw
    have h1 := (h.df hu hw hl e e').lt
    exact (h.le hw e').elim (fun e => irrefl _ (e ▸ h1)) fun h2 => irrefl _ (T.trans h1 h2.lt)

theorem In.wnf_g (hN : NN N s) (hs : size b < s) (h : In N n ρ i b) : WNF (g N n ρ i b) :=
  E_one (N := N) (ρ := ρ) (b := b) h.hn ▸ hN (by simp only [size]; omega) h.ex

theorem kk (hN : NN N s) (hP : PP N s) : KK N s := fun {n ρ i b} hs h => by
  have hr {u} (hu : Lf (i + 1) b u) := K_cases (N := N) (n := n) (ρ := ρ) hu
  refine ⟨fun {u} hu => ?_, fun hu => ?_, fun hu => ?_, fun {u v} hu hv hl => ?_⟩
  · obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := hr hu
    · exact h3 ▸ (h.cut hu h1).wnf_g hN (by omega)
    · exact h3 ▸ .M' (Nat.succ_pos _)
  · obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := hr hu
    · exact h3 ▸ g_nd.ne
    · rw [h3]; nofun
  · obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := hr hu
    · exact .inl (h3 ▸ MahloOCF.lt_of_lev_lt' (by rw [g_nd.lev]; exact Nat.lt_succ_self _))
    · exact .inr h3
  · obtain ⟨r, h1, h2, h3⟩ | ⟨h1, _⟩ := hr hu
    · obtain ⟨r', h1', h2', h3'⟩ | ⟨h1', h3'⟩ := hr hv
      · rw [h3, h3', ← E_one h.hn, ← E_one h.hn]
        exact hP (by simp only [size]; omega) (by simp only [size]; omega) (h.cut hu h1).ex (h.cut hv h1').ex
          (.c1 h.hn (h.df hu hv hl h1 h1'))
      · rw [h3, h3']; exact MahloOCF.lt_of_lev_lt' (by rw [g_nd.lev]; exact Nat.lt_succ_self _)
    · exact absurd_le hl (h.max hu hv h1)

/-- 葉の値が `M` か `δ` 未満なら、崩壊先の引数は `C` に入る -/
theorem In.dd_inC (h : In N n ρ i b) (hγ : lev γ = N + 4 + 2 * (N - i))
    (hu : ∀ u, Lf (i + 1) b u → K N n ρ i b u = .M (i + 1) ∨ Lt (K N n ρ i b u) δ) : inC (dd N n ρ i b) γ δ = true := by
  refine inC_ad.2 ⟨MahloOCF.inC_M _ _ _, inC_E h.top (fun u h' => ?_) fun _ => by omega⟩
  obtain h1 | h1 := hu u h'
  · rw [h1]; exact MahloOCF.inC_M _ _ _
  · obtain ⟨_, _, _, h3⟩ | ⟨_, h3⟩ := K_cases (N := N) (n := n) (ρ := ρ) h'
    · rw [h3] at h1 ⊢; exact g_nd.inC h1
    · rw [h3]; exact MahloOCF.inC_M _ _ _

theorem mk_xi {m : Nat} (hm : 1 ≤ m) (hd : WNF d) (h : inC d d (.M m) = true) : WNF (.Xi m d) := by
  show MahloOCF.isNF _ = true
  simp only [MahloOCF.isNF, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hm, hd⟩, h⟩

theorem In.wnf_dd (hN : NN N s) (hK : KK N s) (hs : size b ≤ s) (h : In N n ρ i b) : WNF (dd N n ρ i b) := by
  have hb := h.up hK hs
  have hi := h.hi
  refine wnf_ad (.M' (by omega)) rfl (hN hs hb) (.inl (MahloOCF.lt_of_lev_lt' ?_))
  have := lev_E (by omega) hb.top hb.ok
  simp only [lev]; omega

theorem In.wnf_xi (hN : NN N s) (hK : KK N s) (hs : size b ≤ s) (h : In N n ρ i b) :
    WNF (.Xi (i + 1) (dd N n ρ i b)) :=
  mk_xi (Nat.succ_pos _) (h.wnf_dd hN hK hs) (h.dd_inC lev_dd fun _ hu => ((hK hs h).top hu).symm)

/-! ## 崩壊の比較 -/

theorem xi_lt (h : Lt d d') (h' : inC d d' (.Xi m d') = true) : Lt (.Xi m d) (.Xi m d') :=
  (MahloOCF.lt_xi_xi0 h.ne).2 (.inl ⟨h, h'⟩)

theorem Nd.base (h : Nd i e) (hd : MahloOCF.inC d d e = true) : baseOf (.Xi (i + 1) d) e = true :=
  (MahloOCF.baseOf_xi_iff _ _ _).2 ⟨by
    rw [Nat.add_sub_cancel, kTerm]
    split
    · exact MahloOCF.zero_lt h.ne
    · exact h.M_lt .refl, hd⟩

theorem coll_lt (h1 : WNF (.Xi (i + 1) d)) (h2 : WNF (.Xi (i + 1) d')) (h : Lt (.Xi (i + 1) d) (.Xi (i + 1) d'))
    (he : e = .Xi (i + 1) d ∨ ∃ a, e = .Psi (.Xi (i + 1) d) a)
    (hf : f = .Xi (i + 1) d' ∨ ∃ a, f = .Psi (.Xi (i + 1) d') a) (hd : inC d d f = true) :
    Lt e f ∧ Lt e (.Xi (i + 1) d') := by
  have hb : baseOf (.Xi (i + 1) d) f = true :=
    Nd.base (hf.imp (fun h => ⟨_, h⟩) fun ⟨a, h⟩ => ⟨_, a, h⟩) hd
  obtain rfl | ⟨a, rfl⟩ := he
  · refine ⟨?_, h⟩
    obtain rfl | ⟨a, rfl⟩ := hf
    · exact h
    · refine (MahloOCF.lt_xi_psiY (n := i + 1) rfl).2 fun h' => ?_
      have := (MahloOCF.lt_psi_xiY (n := i + 1) rfl).1 h'
      rw [MahloOCF.swapY h1 h2, h, hb] at this
      exact this.elim (· rfl) nofun
  · have h' := MahloOCF.lt_psi_xi_of_tgt (α := a) (n := i + 1) rfl h
    refine ⟨?_, h'⟩
    obtain rfl | ⟨a, rfl⟩ := hf
    · exact h'
    · exact (MahloOCF.lt_psi_psiY (π := .Xi (i + 1) d) (σ := .Xi (i + 1) d') rfl).2 (.inr (.inr ⟨h.ne, h.asymmY h1 h2, hb⟩))

/-- `f` の崩壊先の引数に、`e` 未満でない部分があって `C` に入らない場合 -/
theorem coll_lt' (h1 : WNF (.Xi (i + 1) d)) (h2 : WNF (.Xi (i + 1) d')) (he : WNF (.Psi (.Xi (i + 1) d) a))
    (hf : f = .Xi (i + 1) d' ∨ ∃ a, f = .Psi (.Xi (i + 1) d') a) (hd : inC d d f = true)
    {p b : Tm} (hp : Tm.Psi p b ∈ fr (.M (i + 1)) d') (hb : ¬ Lt b d') (hl : ¬ Lt (.Psi p b) (.Psi (.Xi (i + 1) d) a)) :
    Lt (.Psi (.Xi (i + 1) d) a) f ∧ Lt (.Psi (.Xi (i + 1) d) a) (.Xi (i + 1) d') := by
  have hn : inC d' d' (.Psi (.Xi (i + 1) d) a) = false := by
    refine Bool.eq_false_iff.2 fun h => ?_
    have := MahloOCF.fr_of_inC d' (fun w _ hw hw' => hw (MahloOCF.lt_of_lev_lt' (by
      have := MahloOCF.lev_le_of_lt_gen hw'; simp only [lev] at *; omega))) h _ hp
    exact (MahloOCF.inC_psi_iff.1 this).elim hl fun h => hb h.2.2
  have h' := MahloOCF.lt_psi_xi_of_not_inC (ρ := .Xi (i + 1) d) (n := i + 1) rfl hn
  obtain h3 | h3 | h3 := MahloOCF.triY h1 h2
  · exact coll_lt h1 h2 h3 (.inr ⟨_, rfl⟩) hf hd
  · injection h3 with _ h3
    subst h3
    have := (MahloOCF.goodYL (MahloOCF.wnf_list1 he)).base_self (MahloOCF.mem_subsL_self (.head _))
    rw [((MahloOCF.baseOf_xi_iff _ _ _).1 this).2] at hn
    nomatch hn
  · refine ⟨?_, h'⟩
    obtain rfl | ⟨a, rfl⟩ := hf
    · exact h'
    · exact (MahloOCF.lt_psi_psiY (π := .Xi (i + 1) d) (σ := .Xi (i + 1) d') rfl).2 (.inr (.inl ⟨h3.ne.symm, h3, by
        rw [MahloOCF.baseOf_xi, hn, Bool.and_false]⟩))

/-- 引数の大小は、値の大小になる -/
theorem gm (hN : NN N s) (hP : PP N s) : ∀ {b c : T} {ρ ρ'}, size b ≤ s → size c ≤ s → In N n ρ i b → In N n ρ' i c →
    Df n ρ ρ' b c → WNF (g N n ρ i b) →
    Lt (g N n ρ i b) (g N n ρ' i c) ∧ Lt (g N n ρ i b) (.Xi (i + 1) (dd N n ρ' i c)) := by
  intro b c
  induction hs : size b + size c using Nat.strongRecOn generalizing b c with
  | ind t IH =>
  subst hs
  intro ρ ρ' hsb hsc hb hc hD hg
  have hK : KK N s := kk hN hP
  have hn : n ≤ i + 1 := Nat.le_succ_of_le hb.hn
  have hπ := hb.wnf_xi hN hK hsb
  have hπ' := hc.wnf_xi hN hK hsc
  -- `b` の側の定数は `c` の値より小さい
  have hcon u (hu : Lf (i + 1) b u) : K N n ρ i b u = .M (i + 1) ∨
      Lt (K N n ρ i b u) (g N n ρ' i c) ∧ Lt (K N n ρ i b u) (.Xi (i + 1) (dd N n ρ' i c)) := by
    obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := K_cases (N := N) (n := n) (ρ := ρ) hu
    · refine .inr (h3 ▸ IH _ (by omega) rfl (by omega) hsc (hb.cut hu h1) hc ?_ ((hb.cut hu h1).wnf_g hN (by omega)))
      obtain rfl | h := hb.le hu h1
      · exact absurd h2 (Nat.lt_irrefl _)
      · exact h.trans hD (fun _ h => hb.ok.wnf (hb.lfr hu h1 h)) (fun _ => hb.ok.wnf) fun _ => hc.ok.wnf
    · exact .inl h3
  have hd := hb.dd_inC (γ := dd N n ρ i b) lev_dd fun u hu => (hcon u hu).imp id And.left
  have shape {ρ b} : g N n ρ i b = .Xi (i + 1) (dd N n ρ i b) ∨ ∃ a, g N n ρ i b = .Psi (.Xi (i + 1) (dd N n ρ i b)) a := by
    rw [g_eq]; split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  -- `c` の葉の値に `b` の値以上のものがあるとき
  have big {u z} (hrec : ins i b (lst i b) = some b) (hu : Lf (i + 1) c u) (hz : ins i c u = some z) (hzs : size z < size c)
      (hrz : ins i z (lst i z) = some z) (hl : ¬ Lt (g N n ρ' i z) (g N n ρ i b)) :
      Lt (g N n ρ i b) (g N n ρ' i c) ∧ Lt (g N n ρ i b) (.Xi (i + 1) (dd N n ρ' i c)) := by
    have hKu := K_g (N := N) (n := n) (ρ := ρ') hz hzs
    have hnd : Nd i (K N n ρ' i c u) := hKu ▸ g_nd
    have hp := fr_E (N := N) hu hnd (MahloOCF.lt_of_lev_lt' (by rw [hnd.lev]; exact Nat.lt_succ_self _))
    rw [hKu, g_psi hrz] at hp
    rw [g_psi hrz] at hl
    rw [g_psi hrec] at hl hg ⊢
    refine coll_lt' hπ hπ' hg shape hd (fr_ad (.inr hp)) (fun h => ?_) hl
    have := MahloOCF.lev_le_of_lt_gen h
    rw [lev_dd, lev_ad] at this
    simp only [lev] at this; omega
  -- 階 `i + 1` で比べられるとき
  have fin (h : Df (i + 1) (K N n ρ i b) (K N n ρ' i c) b c) :
      Lt (g N n ρ i b) (g N n ρ' i c) ∧ Lt (g N n ρ i b) (.Xi (i + 1) (dd N n ρ' i c)) :=
    coll_lt hπ hπ' (xi_lt (lt_ad2 rfl (hP hsb hsc (hb.up hK hsb)
      (hc.up hK hsc) h)) (hb.dd_inC lev_dd fun u hu => (hcon u hu).imp id And.right)) shape shape hd
  obtain ⟨C, w, v, hS, hr, hv0, hsp⟩ := hD.split hn
  have hszc := hS.flip.size_le
  have hszv := size_pos hv0
  -- 共通の部分の葉では、打ち切った結果も同じ
  have common {u r} (hu : Lf (i + 1) (C Z) u) (h : ins i (C Z) u = some r) (hr' : size r ≤ size b) :
      g N n ρ i r = g N n ρ' i r ∧ size r < size c := by
    have h1 := hS.pre h
    have h2 := hS.flip.pre h
    have hub := hS.lf .refl (.inl hu)
    have huc := hS.flip.lf .refl (.inl hu)
    refine ⟨?_, (ins_size hu h).elim (fun h => by omega) fun h => by subst h; omega⟩
    rw [← E_one hb.hn, ← E_one hb.hn]
    refine E_rel (s := s) hK (by simp only [size]; omega) (by simp only [size]; omega) (.refl fun x hx => hr x ?_)
      (hb.cut hub h1).ex (hc.cut huc h2).ex
    obtain hx | ⟨_, hx⟩ | ⟨_, hx⟩ := hx
    · have := hb.hn; exfalso; omega
    · exact (ins_Lf h hn hx).elim id (hu.trans hn)
    · nomatch hx
  have hub {u} (hu : Lf (i + 1) (C Z) u) : Lf (i + 1) b u := hS.lf .refl (.inl hu)
  have agree (h1 : ∀ u, Lf (i + 1) (C Z) u → ins i b u ≠ some b) u (hu : Lf (i + 1) (C Z) u) :
      K N n ρ i b u = K N n ρ' i c u := by
    obtain ⟨r, h⟩ := ins_self hu
    have h3 := (ins_size (hub hu) (hS.pre h)).resolve_right fun e => h1 u hu (e ▸ hS.pre h)
    have ⟨h4, h5⟩ := common hu h (Nat.le_of_lt h3)
    rw [K_g (hS.pre h) h3, K_g (hS.flip.pre h) h5, h4]
  -- `b` が共通の部分と末尾の葉で終わっていないとき
  have rest (h1 : ∀ u, Lf (i + 1) (C Z) u → ins i b u ≠ some b) (h2 : Lf (i + 1) w w → ins i b w ≠ some b) :
      Lt (g N n ρ i b) (g N n ρ' i c) ∧ Lt (g N n ρ i b) (.Xi (i + 1) (dd N n ρ' i c)) := by
    refine fin (hS.df .refl (agree h1) ?_)
    · obtain ⟨hw, hv, hwv⟩ | h := hsp
      · have hbw := hS.lf .refl (.inr hw)
        have hcv := hS.flip.lf .refl (.inr hv)
        have key : Lt (K N n ρ i b w) (K N n ρ' i c v) := by
          obtain ⟨r, h3, h4, h5⟩ | ⟨h3, _⟩ := K_cases (N := N) (n := n) (ρ := ρ) hbw
          · obtain ⟨r', h3', h4', h5'⟩ | ⟨_, h5'⟩ := K_cases (N := N) (n := n) (ρ := ρ') hcv
            · rw [h5, h5']
              refine (IH _ (by omega) rfl (by omega) (by omega) (hb.cut hbw h3) (hc.cut hcv h3') ?_
                ((hb.cut hbw h3).wnf_g hN (by omega))).1
              cases h6 : ins i (C Z) w with
              | none =>
                rw [hS.hole h6 hw (.inr rfl)] at h3
                rw [hS.flip.hole (ins_none_mono (.inl hwv.lt) h6) hv (.inr rfl)] at h3'
                cases h3; cases h3'
                exact (hS.self w v).df hn hr hwv
              | some r1 =>
                rw [hS.pre h6] at h3
                cases h3
                have hx v (h : Lf n (C Z) v) : Lf n b v := hS.lf hn (.inl h)
                cases h7 : ins i (C Z) v with
                | some r2 =>
                  rw [hS.flip.pre h7] at h3'
                  cases h3'
                  exact ins_mono hn hb.ok hx (fun _ => hb.lf hbw) hr hv hwv h6 h7
                | none =>
                  rw [hS.flip.hole h7 hv (.inr rfl)] at h3'
                  cases h3'
                  have h8 : Df n ρ ρ' (C Z) (C v) := (hS.self Z v).df hn hr (by
                    obtain ⟨_, _, _, rfl, _⟩ := hv.idx; exact .z)
                  obtain rfl | h9 := ins_le hn hb.ok hx (fun _ => hb.lf hbw) h6
                  · exact h8
                  · refine h9.trans h8 (fun _ h => ?_) (fun _ h => hb.ok.wnf (hx _ h)) fun u h => ?_
                    · exact hb.ok.wnf ((ins_Lf h6 hn h).elim (hx _) (hb.lf hbw))
                    · exact hc.ok.wnf ((hS.lfC hn h).elim (fun h => hS.flip.lf hn (.inl h)) (hc.lf hcv))
            · rw [h5, h5']; exact MahloOCF.lt_of_lev_lt' (by rw [g_nd.lev]; exact Nat.lt_succ_self _)
          · exact absurd h3 (h2 hw)
        obtain ⟨_, _, _, rfl, h3⟩ := hw.idx
        obtain ⟨_, _, _, rfl, h4⟩ := hv.idx
        exact .lf h3 h4 key hwv.lt
      · exact h _ _
  by_cases hrec : ins i b (lst i b) = some b
  · have hu0 : Lf (i + 1) b (lst i b) := lst_Lf.resolve_left fun h => ins_Z_ne (h ▸ hrec)
    have hu0Z : lst i b ≠ Z := by obtain ⟨_, _, _, e, _⟩ := hu0.idx; rw [e]; nofun
    cases h : ins i (C Z) (lst i b) with
    | some r =>
      have h1 := hS.pre h
      rw [hrec] at h1
      cases h1
      have h2 := hS.mem hu0Z h
      have h3 := hS.flip.lf .refl (.inl h2)
      have h4 := hS.flip.pre h
      have h5 := (ins_size h3 h4).resolve_right fun e => irrefl _ (e ▸ hD.lt)
      exact big hrec h3 h4 h5 hrec ((common h2 h .refl).1 ▸ Lt.irrefl _)
    | none =>
      have h1 u (hu : Lf (i + 1) (C Z) u) : ins i b u ≠ some b := fun h2 =>
        ins_ne_none hu (.inr rfl) (lst_ins h2 ▸ h)
      obtain ⟨hw, hv, hwv⟩ | hix := hsp
      · by_cases hw' : ins i b w = some b
        · have hl := lst_ins hw'
          rw [← hl] at h
          have h3 := hS.hole h hw (.inr rfl)
          have h4 := ins_none_mono (.inl hwv.lt) h
          have h5 := hS.flip.hole h4 hv (.inr rfl)
          have hcv := hS.flip.lf .refl (.inr hv)
          have hbw := hS.lf .refl (.inr hw)
          rw [hw'] at h3
          injection h3 with h3
          obtain h6 | h6 := ins_size hcv h5
          · have h7 := (hS.self v v).hole h4 hv (.inr rfl)
            have h8 := hc.cut hcv h5
            refine big hrec hcv h5 h6 (lst_ins h7 ▸ h7) fun h9 => ?_
            refine (IH _ (by omega) rfl hsb (by omega) hb h8 ?_ hg).1.asymmY hg (h8.wnf_g hN (by omega)) h9
            exact h3 ▸ (hS.self w v).df hn hr hwv
          · rw [h6] at h5
            have hsw := hw.size
            have hd' : dd N n ρ i b = dd N n ρ' i c := by
              refine congrArg _ (E_rel hK (by omega) (by omega) ?_ (hb.up hK hsb)
                (hc.up hK hsc))
              have := hS.rel .refl (agree h1) (by
                obtain ⟨_, _, _, e1, h3⟩ := hw.idx
                obtain ⟨_, _, _, e2, h4⟩ := hv.idx
                rw [e1, e2]
                refine .lf h3 h4 ?_
                rw [← e1, ← e2, K_M hw', K_M h5])
              rwa [← h3, h6] at this
            have h7 := lst_ins h5
            have hs1 := hbw.size
            have hs2 := hcv.size
            rw [g_psi hrec] at hg ⊢
            rw [g_psi (h7 ▸ h5), ← hd', ← hl, ← h7]
            rw [← hl] at hg
            exact ⟨MahloOCF.lt_psi_psi_same.2 (lt_ad2 rfl (hP (by omega) (by omega) (hb.leaf hbw) (hc.leaf hcv) hwv)),
              MahloOCF.lt_psi_targetY hg⟩
        · exact rest h1 fun _ => hw'
      · exact fin (hS.df .refl (agree h1) (hix _ _))
  · have h1 {u} : ins i b u ≠ some b := fun h => hrec (lst_ins h ▸ h)
    exact rest (fun _ _ => h1) fun _ => h1

/-! ## 標準形を保つこと -/

/-- 閉じている `y` の値は、末尾の葉 `w` を引数とする `Ψ` の段で作れる -/
theorem psi_inC (hN : NN N s) (hP : PP N s) (hsb : size b ≤ s) (hb : In N n ρ i b) (hw : Lf (i + 1) b w) :
    ∀ {y : T}, size y ≤ size b → isNF y → top y ≤ N + 1 → (∀ u, Lf n y u → Lf n b u) → y < M i → V i b w y →
      inC (E N n ρ y) (ad (.M (N + 4 + 2 * (N - i))) (E N n ρ w)) (g N n ρ i b) = true := by
  intro y
  induction hs : size y using Nat.strongRecOn generalizing y with
  | ind t IH =>
  subst hs
  intro hsy hnf htop hsub hyM hV
  have hy : Ex N n ρ y := ⟨hnf, htop, hb.ok.sub hsub⟩
  have hn := hb.hn
  have hi := hb.hi
  have hlev : lev (ad (.M (N + 4 + 2 * (N - i))) (E N n ρ w)) = N + 5 + 2 * (N - i) := by
    rw [lev_ad]; simp only [lev]; omega
  cases y with
  | Z => rw [E_Z]; exact MahloOCF.inC_zero _ _
  | P k b1 c1 =>
  have hki := P_M.1 hyM
  obtain hk | hk := Nat.lt_or_ge k n
  · rw [E_leaf hk]
    have hL : Lf n (P k b1 c1) (P k b1 c1) := .here hk
    obtain h | h := hy.ok.top hL
    · refine inC_of_lev (hy.ok.wnf hL) ?_
      have := MahloOCF.lev_le_of_lt_MY (by omega) (hy.ok.wnf hL) h
      rw [g_nd.lev]; omega
    · rw [h]; exact MahloOCF.inC_M _ _ _
  simp only [size] at hsy IH
  cases hV with
  | p hV1 hV2 hV3 =>
  have hb1 := hy.left hk
  have hc1 := hy.right hk
  have hsub1 u (hu : Lf n b1 u) := hsub u (.l hk hu)
  rw [E_node hk, inC_ad]
  refine ⟨?_, IH _ (by omega) rfl (by omega) hc1.nf hc1.top (fun u hu => hsub u (.r hk hu))
    (T.trans hy.nf.2.2.1 hyM) hV3⟩
  obtain hki | rfl := Nat.lt_or_eq_of_le hki
  · exact g_nd.inC (MahloOCF.lt_of_lev_lt' (by rw [g_nd.lev, g_nd.lev]; exact Nat.succ_lt_succ hki))
  obtain h | h := total b1 b
  · exact g_nd.inC (gm hN hP (by omega) hsb hb1 hb (.of_lt (fun u v hu hv hl => hb.ok.mono (hsub1 u hu) hv hl) h)
      (hb1.wnf_g hN (by omega))).1
  have h : b < b1 := h.resolve_right fun e => by subst e; omega
  replace hV1 := hV1 rfl h
  replace hV2 := hV2 rfl h
  have hd : inC (dd N n ρ k b1) (ad (.M (N + 4 + 2 * (N - k))) (E N n ρ w)) (g N n ρ k b) = true ∧
      Lt (dd N n ρ k b1) (ad (.M (N + 4 + 2 * (N - k))) (E N n ρ w)) := by
    refine ⟨inC_ad.2 ⟨MahloOCF.inC_M _ _ _, inC_E hb1.top (fun u hu => ?_) fun _ => by omega⟩,
      MahloOCF.lt_of_lev_lt' (by rw [lev_dd]; omega)⟩
    obtain ⟨r, h1, h2, h3⟩ | ⟨_, h3⟩ := K_cases (N := N) (n := n) (ρ := ρ) hu
    · have hr := (hb1.cut hu h1).ex
      rw [h3, ← E_one hk]
      refine IH (size (P k r Z)) (by simp only [size]; omega) rfl (by simp only [size]; omega) hr.nf hr.top (fun u hu' => ?_)
        (.inl (Nat.lt_succ_self _)) (.p (fun _ _ v hv => ?_) (fun _ _ v hv => ?_) .z)
      · obtain hx | ⟨_, hx⟩ | ⟨_, hx⟩ := hu'
        · exfalso; omega
        · exact hsub1 _ (hb1.lfr hu h1 hx)
        · nomatch hx
      · exact hV1 v ((ins_Lf h1 .refl hv).elim id (hu.trans .refl))
      · exact hV2 v ((ins_Lf h1 .refl hv).elim id (hu.trans .refl))
    · rw [h3]; exact MahloOCF.inC_M _ _ _
  rw [g_eq (b := b1)]
  split
  · rename_i hrec
    have hl : Lf (k + 1) b1 (lst k b1) := lst_Lf.resolve_left fun h => ins_Z_ne (h ▸ hrec)
    have hs := hl.size
    have hs' := hw.size
    have hl' := hb1.leaf hl
    obtain ⟨_, _, hM⟩ := hl.fw
    refine MahloOCF.inC_psi_iff.2 (.inr ⟨MahloOCF.inC_xi_iff.2 (.inr hd), inC_ad.2 ⟨MahloOCF.inC_M _ _ _, ?_⟩,
      lt_ad2 rfl (hP (by omega) (by omega) hl' (hb.leaf hw) (.of_lt (fun u v hu hv hl0 => ?_) (hV1 _ hl)))⟩)
    · exact IH _ (by omega) rfl (by omega) hl'.nf hl'.top (fun u hu => hsub1 _ (hb1.lf hl hu)) hM (hV2 _ hl)
    · exact hb.ok.mono (hsub1 _ (hb1.lf hl hu)) (hb.lf hw hv) hl0
  · exact MahloOCF.inC_xi_iff.2 (.inr hd)

theorem nn_succ (hN : NN N s) (hP : PP N s) : NN N (s + 1) := by
  intro n ρ x hs hx
  cases x with
  | Z => rw [E_Z]; exact MahloOCF.WNF.zero
  | P k b c =>
  obtain hk | hk := Nat.lt_or_ge k n
  · rw [E_leaf hk]; exact hx.ok.wnf (.here hk)
  simp only [size] at hs
  have hb := hx.left hk
  have hc := hx.right hk
  have hπ := hb.wnf_xi hN (kk hN hP) (by omega)
  have hi := hb.hi
  have hg : WNF (g N n ρ k b) := by
    rw [g_eq]
    split
    · rename_i hrec
      have hw : Lf (k + 1) b (lst k b) := lst_Lf.resolve_left fun h => ins_Z_ne (h ▸ hrec)
      have hw' := hb.leaf hw
      have hsw := hw.size
      refine .mk_psi ⟨.inr (.inr ⟨_, _, rfl⟩), hπ, wnf_ad (.M' (by omega)) rfl (hN (by omega) hw')
        (.inl (MahloOCF.lt_of_lev_lt' ?_)), fun m d e => ?_, ?_⟩
      · have := lev_E (by omega) hw'.top hw'.ok
        simp only [lev]; omega
      · injection e with _ e
        rw [← e]
        exact MahloOCF.lt_of_lev_lt' (by rw [lev_dd, lev_ad]; simp only [lev]; omega)
      · rw [← g_psi hrec]
        refine inC_ad.2 ⟨MahloOCF.inC_M _ _ _, ?_⟩
        obtain ⟨_, _, hM⟩ := hw.fw
        exact psi_inC hN hP (by omega) hb hw hsw hw'.nf hw'.top (fun u => hb.lf hw) hM (.leaf hb.nf hw)
    · exact hπ
  rw [E_node hk]
  refine wnf_ad hg g_nd.prin (hN (by omega) hc) ?_
  cases c with
  | Z => rw [E_Z]; exact .inl (MahloOCF.zero_lt g_nd.ne)
  | P k' b' c' =>
  obtain hk' | hk' := Nat.lt_or_ge k' n
  · rw [E_leaf hk']
    obtain h | h := hc.ok.top (.here hk')
    · have := MahloOCF.lev_le_of_lt_MY (by omega) (hc.ok.wnf (.here hk')) h
      exact .inl (MahloOCF.lt_of_lev_lt' (by rw [g_nd.lev]; omega))
    · rw [h]; exact .inl (g_nd.M_lt hk)
  rw [E_node hk']
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := hx.nf.2.2.1
  · exact .inl (MahloOCF.lt_of_lev_lt' (by rw [lev_ad, g_nd.lev, g_nd.lev]; exact Nat.succ_lt_succ h))
  · have hb' := hc.left hk
    simp only [size] at hs
    exact .inl (lt_ad1 (f := .zero) g_nd.prin g_nd.prin (gm hN hP (by omega) (by omega) hb' hb
      (.of_lt (fun u v hu hv hl => hx.ok.mono (.r hk (.l hk hu)) (.l hk hv) hl) h) (hb'.wnf_g hN (by omega))).1)
  · exact .inr ⟨_, rfl⟩

theorem pp_succ (hN : NN N s) (hP : PP N s) : PP N (s + 1) := by
  intro n ρ ρ' x y hsx hsy hx hy hD
  have hN' : NN N (s + 1) := nn_succ hN hP
  induction hD with
  | z =>
    rename_i a _ _
    rw [E_Z]
    refine MahloOCF.zero_lt ?_
    obtain hk | hk := Nat.lt_or_ge a n
    · rw [E_leaf hk]; exact hy.ok.ne (.here hk)
    · rw [E_node hk]
      intro h
      have := congrArg lev h
      rw [lev_ad, g_nd.lev] at this
      nomatch this
  | lf h1 h2 h3 h4 => rw [E_leaf h1, E_leaf h2]; exact h3
  | @ix a _ _ a' _ _ h1 h2 =>
    rw [E_node h2]
    obtain hk | hk := Nat.lt_or_ge a n
    · rw [E_leaf hk]
      obtain h | h := hx.ok.top (.here hk)
      · have := MahloOCF.lev_le_of_lt_MY (by omega) (hx.ok.wnf (.here hk)) h
        exact MahloOCF.lt_of_lev_lt' (by rw [lev_ad, g_nd.lev]; omega)
      · rw [h]; exact lt_ad1 (e := .zero) rfl g_nd.prin (g_nd.M_lt h2)
    · rw [E_node hk]
      exact MahloOCF.lt_of_lev_lt' (by rw [lev_ad, lev_ad, g_nd.lev, g_nd.lev]; exact Nat.succ_lt_succ h1)
  | c1 h1 h2 _ =>
    simp only [size] at hsx hsy
    rw [E_node h1, E_node h1]
    exact lt_ad1 g_nd.prin g_nd.prin
      (gm hN hP (by omega) (by omega) (hx.left h1) (hy.left h1) h2 ((hx.left h1).wnf_g hN' (by omega))).1
  | c2 h1 h2 _ ih =>
    simp only [size] at hsx hsy
    rw [E_node h1, E_node h1, ← E_one h1, ← E_one h1, E_rel (kk hN hP) (by simp only [size]; omega)
      (by simp only [size]; omega) (.nd h1 (.refl h2) .z) (hx.left h1).ex (hy.left h1).ex, E_one h1]
    exact lt_ad2 g_nd.prin (ih (by omega) (by omega) (hx.right h1) (hy.right h1))

theorem main (N : Nat) : ∀ s, NN N s ∧ PP N s
  | 0 => by
    constructor
    · intro _ _ x h _
      cases x with
      | Z => rw [E_Z]; exact MahloOCF.WNF.zero
      | P => nomatch h
    · intro _ _ _ _ y _ h _ _ hD
      cases y with
      | Z => exact (not_lt_Z _ hD.lt).elim
      | P => nomatch h
  | s + 1 => ⟨nn_succ (main N s).1 (main N s).2, pp_succ (main N s).1 (main N s).2⟩

/-! ## 可算な標準形 -/

/-- 添字が `N` 以下の標準形の値 -/
def val (N : Nat) : T → Tm := E N 0 fun _ => .zero

theorem no_leaf : ¬ Lf 0 x u := fun h => by obtain ⟨_, _, _, _, h⟩ := h.idx; nomatch h

theorem Ex.zero (h : isNF x) (hx : T.top x ≤ N + 1) : Ex N 0 (fun _ => .zero) x :=
  ⟨h, hx, ⟨fun h => (no_leaf h).elim, fun h => (no_leaf h).elim, fun h => (no_leaf h).elim, fun h => (no_leaf h).elim⟩⟩

theorem val_wnf (h : isNF x) (hx : top x ≤ N + 1) : WNF (val N x) := (main N _).1 .refl (.zero h hx)

theorem val_lt (h : isNF x) (hx : top x ≤ N + 1) (h' : isNF y) (hy : top y ≤ N + 1) (hl : x < y) :
    Lt (val N x) (val N y) :=
  (main N (max (size x) (size y))).2 (Nat.le_max_left _ _) (Nat.le_max_right _ _) (.zero h hx) (.zero h' hy)
    (.of_lt (fun _ _ h => (no_leaf h).elim) hl)

/-- `Ψ_{Ω_0}` の値 -/
abbrev psi0 (a : Tm) : Tm := .Psi (.Om .zero) a

/-- 添字が `N` 以下の可算な標準形の値 -/
def cnt (N : Nat) : T → Tm
  | Z => .zero
  | P _ w c => ad (psi0 (ad (.M (3 * N + 5)) (val N w))) (cnt N c)

/-- 可算な標準形の写像。先頭に、`x` の添字の上限だけで決まる大きな項を置く -/
def toMahlo : T → Tm
  | Z => .zero
  | x => ad (psi0 (.M (3 * T.top x + 6))) (cnt (T.top x) x)

theorem psi0_wnf (h : WNF a) (hC : ∀ δ, inC a a δ = true) : WNF (psi0 a) :=
  .mk_psi ⟨.inl rfl, .om_zero, h, nofun, hC _⟩

theorem cnt_arg_wnf (h : isNF w) (hw : top w ≤ N + 1) : WNF (psi0 (ad (.M (3 * N + 5)) (val N w))) := by
  have hE := Ex.zero h hw
  refine psi0_wnf (wnf_ad (.M' (by omega)) rfl (val_wnf h hw) (.inl (MahloOCF.lt_of_lev_lt' ?_))) fun δ =>
    inC_ad.2 ⟨MahloOCF.inC_M _ _ _, inC_E hw (fun _ h => (no_leaf h).elim) fun _ => ?_⟩
  · have := lev_E (Nat.zero_le _) hw hE.ok
    simp only [lev, val]; omega
  · rw [lev_ad]; simp only [lev]; omega

theorem cnt_wnf (h : isNF x) (hx : top x ≤ N + 1) (h0 : x < M 0) : WNF (cnt N x) := by
  induction x with
  | Z => exact .zero
  | P k w c _ ih =>
    simp only [top, Nat.max_le] at hx
    have hc := ih h.2.1 hx.2.2 (T.trans h.2.2.1 h0)
    refine wnf_ad (cnt_arg_wnf h.1 hx.2.1) rfl hc ?_
    cases c with
    | Z => exact .inl (MahloOCF.zero_lt nofun)
    | P k' w' c' =>
      simp only [top, Nat.max_le] at hx
      obtain h1 | ⟨_, h1 | ⟨rfl, _⟩⟩ := h.2.2.1
      · have := P_M.1 h0; exfalso; omega
      · exact .inl (lt_ad1 (f := .zero) rfl rfl (MahloOCF.lt_psi_psi_same.2
          (lt_ad2 rfl (val_lt h.2.1.1 hx.2.2.2.1 h.1 hx.2.1 h1))))
      · exact .inr ⟨_, rfl⟩

theorem cnt_lt (h : isNF x) (hx : top x ≤ N + 1) (h' : isNF y) (hy : top y ≤ N + 1) (h0 : y < M 0) (hl : x < y) :
    Lt (cnt N x) (cnt N y) := by
  induction x generalizing y with
  | Z => cases y with
    | Z => exact hl.elim
    | P _ _ c => exact MahloOCF.zero_lt (by rw [cnt]; cases cnt N c <;> nofun)
  | P k w c _ ih => cases y with
    | Z => exact hl.elim
    | P k' w' c' =>
      simp only [top, Nat.max_le] at hx hy
      obtain h1 | ⟨_, h1 | ⟨rfl, h1⟩⟩ := hl
      · have := P_M.1 h0; exfalso; omega
      · exact lt_ad1 rfl rfl (MahloOCF.lt_psi_psi_same.2 (lt_ad2 rfl (val_lt h.1 hx.2.1 h'.1 hy.2.1 h1)))
      · exact lt_ad2 rfl (ih h.2.1 hx.2.2 h'.2.1 hy.2.2 (T.trans h'.2.2.1 h0) h1)

/-- 階 1 以上の節しか通らない文脈では、しきい値の条件はいつも成り立つ -/
theorem G_triv (hw : w < M 0) {c : T → Prop} {W : T → T → Prop} {φ φ' : T → Prop} (hφ : ∀ t, M 0 ≤ t → φ t) :
    G 0 (w < ·) c W φ x → G 0 Tt c W φ' x := by
  induction x generalizing c W φ φ' with
  | Z => exact fun _ => trivial
  | P k x y ihx ihy =>
    refine fun h => ⟨fun hk => (h.1 hk).imp (ihx fun t _ => hφ _ (ge_P hk)) (ihy fun t _ => hφ _ (ge_P hk)), fun e _ => ?_⟩
    have ⟨h1, h2, h3⟩ := h.2 e (hφ _ (.inr rfl))
    exact ⟨h1, ihx (fun t => lt_le hw) h2, ihy (fun _ _ => trivial) h3⟩

/-- 引数がどれも `M L` 未満なら、添字はどれも `L` 以下 -/
theorem top_le {L : Nat} (h : isNF x) (hx : x < M L) (hH : ∀ m, H m Tt (· < P m (M L) Z) Tt x) : top x ≤ L + 1 := by
  induction x with
  | Z => exact Nat.zero_le _
  | P k s t ihs iht =>
    have h1 := (hH k).2 rfl trivial
    have hs := lt_P1' h1.1
    have := P_M.1 hx
    simp only [top, Nat.max_le]
    refine ⟨by omega, ihs h.1 hs fun m => ?_, iht h.2.1 (T.trans h.2.2.1 hx) fun m => ?_⟩ <;>
      obtain hm | rfl | hm := Nat.lt_trichotomy m k
    · exact mono_φ (fun _ _ _ => trivial) ((hH m).1 hm).1
    · exact h1.2.1
    · exact mono_S (fun _ _ h => T.trans h (lt_P1 hs)) (G_mono (fun _ => id) (fun _ h _ => T.trans h (lt_P1 hs))
        (fun _ _ h _ => h) (fun _ _ => id) (h.2.2.2.1 m hm))
    · exact mono_φ (fun _ _ _ => trivial) ((hH m).1 hm).2
    · exact h1.2.2
    · exact triv (T.trans h.2.2.1 (.inl hm))

/-- 先頭の項の、引数の引数の先頭の添字 -/
def ld : T → Nat
  | P _ (P _ (P m _ _) _) _ => m
  | _ => 0

theorem ld_mono (h : x ≤ y) (hy : y < P 0 (M 0) Z) : ld x ≤ ld y := by
  match x, y with
  | Z, _ | P _ Z _, _ | P _ (P _ Z _) _, _ => exact Nat.zero_le _
  | P k (P l (P m _ _) _) _, Z => exact (h.elim id nofun).elim
  | P k (P l (P m _ _) _) _, P k' b _ =>
    have h0 := hy.resolve_left (Nat.not_lt_zero _)
    have hb : b < M 0 := h0.2.resolve_right fun h => not_lt_Z _ h.2
    have h1 := (le_P.1 h).resolve_left (h0.1 ▸ Nat.not_lt_zero _)
    have h2 := h1.2.imp id And.left
    match b, hb, h2 with
    | Z, _, h2 => exact (h2.elim id nofun).elim
    | P l' b' _, hb, h2 =>
      have h3 := (le_P.1 h2).resolve_left (by have := P_M.1 hb; omega)
      have h4 := h3.2.imp id And.left
      match b', h4 with
      | Z, h4 => exact (h4.elim id nofun).elim
      | P _ _ _, h4 => exact idx_le h4

theorem ld_top (h : x ≠ Z) : ld x + 1 ≤ top x := by
  match x with
  | Z => exact absurd rfl h
  | P _ Z _ | P _ (P _ Z _) _ => simp only [ld, top]; omega
  | P k (P l (P m _ _) _) _ => simp only [ld, top]; omega

theorem ot_top (h : isNF x) (h0 : x < P 0 (M 0) Z) : top x ≤ ld x + 1 := by
  have h0' : x < M 0 := T.trans h0 (.inl Nat.zero_lt_one)
  refine top_le h (lt_le h0' (ge_P (Nat.succ_le_succ (Nat.zero_le _)))) fun m => ?_
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · suffices ∀ L, ld x ≤ L → H 0 Tt (· < P 0 (M L) Z) Tt x from this _ .refl
    intro L
    induction x with
    | Z => exact fun _ => trivial
    | P k w c _ ih =>
      intro hL
      have hc := ih h.2.1 (T.trans h.2.2.1 h0) (T.trans h.2.2.1 h0') (Nat.le_trans (ld_mono (.inl h.2.2.1) h0) hL)
      have hk : k = 0 := Nat.le_zero.1 (P_M.1 h0')
      subst hk
      have hw := lt_P1' h0
      have hwL : w < P 0 (M L) Z := by
        match w with
        | Z => trivial
        | P l b _ =>
          have hl := Nat.le_zero.1 (P_M.1 hw)
          subst hl
          refine lt_P.2 (.inr ⟨rfl, .inl ?_⟩)
          match b with
          | Z => trivial
          | P m _ _ => exact .inl (Nat.lt_succ_of_le hL)
      refine ⟨nofun, fun _ _ => ⟨lt_P1 (T.trans hwL (.inl (Nat.succ_pos _))), ?_, hc⟩⟩
      have h1 := ((G_at hw).1 (G_triv (φ' := Tt) hw (fun _ _ => trivial) h.2.2.2.2) trivial).2
      suffices ∀ v, isNF v → v ≤ w → I 0 Tt (· < w) v → H 0 Tt (· < P 0 (M L) Z) Tt v from this w h.1 (.inr rfl) h1
      intro v
      induction v with
      | Z => exact fun _ _ _ => trivial
      | P l b d _ ihd =>
        intro hv hvw hI
        have hl := Nat.le_zero.1 (P_M.1 (le_lt hvw hw))
        subst hl
        have ⟨_, h3, h4⟩ := hI.2 rfl trivial
        have hd := le_le (.inl hv.2.2.1) hvw
        refine ⟨nofun, fun _ _ => ⟨le_lt hvw hwL, ?_, ihd hv.2.1 hd ?_⟩⟩
        · exact G_mono (fun _ => id) (fun _ h _ => T.trans h hwL) (fun _ _ h _ => T.trans h hwL) (fun _ _ => id) h3
        · exact G_mono (fun _ => id) (fun _ _ _ => trivial) (fun _ _ h _ => h) (fun _ _ => id) h4
  · exact triv (T.trans h0 (.inl hm))

theorem top_mono (hx : isNF x) (h0 : y < P 0 (M 0) Z) (hl : x < y) : top x ≤ top y :=
  Nat.le_trans (ot_top hx (T.trans hl h0)) (Nat.le_trans (Nat.succ_le_succ (ld_mono (.inl hl) h0))
    (ld_top fun e => not_lt_Z _ (e ▸ hl)))

theorem toMahlo_eq (h : x ≠ Z) : toMahlo x = ad (psi0 (.M (3 * top x + 6))) (cnt (top x) x) := by
  cases x with
  | Z => exact absurd rfl h
  | P => rfl

/-- 可算な標準形の像は、可算な標準形 -/
theorem toMahlo_wnf (hx : isOT x) : WNF (toMahlo x) ∧ Lt (toMahlo x) (.Om .zero) := by
  have ⟨h, h0⟩ := (isOT_iff x).1 hx
  by_cases hZ : x = Z
  · subst hZ; exact ⟨.zero, MahloOCF.zero_lt nofun⟩
  rw [toMahlo_eq hZ]
  refine ⟨wnf_ad (psi0_wnf (.M' (by omega)) fun _ => MahloOCF.inC_M _ _ _) rfl
    (cnt_wnf h (Nat.le_succ _) (T.trans h0 (.inl Nat.zero_lt_one))) (.inl ?_),
    lt_ad1 (f := .zero) rfl rfl (MahloOCF.lt_psiOm_om_self _ _)⟩
  cases x with
  | Z => exact absurd rfl hZ
  | P => exact lt_ad1 (f := .zero) rfl rfl (MahloOCF.lt_psi_psi_same.2 (MahloOCF.lt_of_lev_lt' (by
      rw [lev_ad]; simp only [lev]; omega)))

/-- 可算な標準形の順序を保つ -/
theorem toMahlo_lt (hx : isOT x) (hy : isOT y) (hl : x < y) : Lt (toMahlo x) (toMahlo y) := by
  have ⟨h, _⟩ := (isOT_iff x).1 hx
  have ⟨h', h0⟩ := (isOT_iff y).1 hy
  have hyZ : y ≠ Z := fun e => not_lt_Z _ (e ▸ hl)
  rw [toMahlo_eq hyZ]
  by_cases hZ : x = Z
  · subst hZ; exact MahloOCF.zero_lt fun e => by have := congrArg lev e; rw [lev_ad] at this; nomatch this
  rw [toMahlo_eq hZ]
  obtain h1 | h1 := Nat.lt_or_eq_of_le (top_mono h h0 hl)
  · exact lt_ad1 rfl rfl (MahloOCF.lt_psi_psi_same.2 (MahloOCF.lt_of_lev_lt' (by simp only [lev]; omega)))
  · rw [h1]
    exact lt_ad2 rfl (cnt_lt h (h1 ▸ Nat.le_succ _) h' (Nat.le_succ _) (T.trans h0 (.inl Nat.zero_lt_one)) hl)

end SideMushroom

/-- info: 'SideMushroom.toMahlo_wnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.toMahlo_wnf

/-- info: 'SideMushroom.toMahlo_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.toMahlo_lt
