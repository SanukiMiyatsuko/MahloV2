import MahloV2.SideMushroom.WellFounded

/-! 標準形の上での `fund` の性質: 標準形の項だけを通ってもとの項に追いつくこと（`exists_fundStep`）、
標準形が基本列で閉じること（`isNF_fund`）、共終数が ω より大きいときに正規関数であること（`fund_mono`・`fund_cont`）、
バッハマン性（`bachmann`）、項がもとの項より小さく、可算な標準形では番号によらず標準形になること（`fund_spec`）。
標準形の有限の判定 `isNF.check`。 -/

namespace SideMushroom

open T

namespace T

variable {m l a : Nat} {β S c k φ : T → Prop} {V V' : T → T → Prop} {L : (T → T) →
  Prop} {x y κ κ' b b0 X u s w p q : T} {A C E f g h K : T → T}

theorem Fw.btw {k} (h : Fw l L C x κ) : x ≤ k → k ≤ C X →
    ∃ κ', Fw l L C k κ' ∧ κ ≤ κ' ∧ κ' ≤ X ∧ (k < C X → κ' < X) := by
  induction h generalizing k with
  | nil => exact fun h h' => ⟨k, .nil, h, h', id⟩
  | c1 ha hL _ ih =>
    intro h1 h2
    obtain ⟨e1, e2, rfl, h3, h4⟩ := btw1 (le_le (le_P2 (Z_le _)) h1) h2
    exact (ih h3 h4).imp fun _ => .imp (.c1 ha hL) (.imp id (.imp id fun h h' => h (lt_P1' h')))
  | c2 ha _ ih =>
    intro h1 h2
    obtain ⟨e2, rfl, h3, h4⟩ := btw2 h1 h2
    exact (ih h3 h4).imp fun _ => .imp (.c2 ha) (.imp id (.imp id fun h h' => h (by simpa [lt_P, irrefl] using h')))

theorem Cx.le (h : Cx l L C) (hx : x ≤ y) : C x ≤ C y := hx.imp h.mono (congrArg C)

theorem Fw.le (h : Fw l L C x κ) (hw : w ≤ κ) : C w ≤ x := by
  induction h with
  | nil => exact hw
  | c1 _ _ _ ih => exact le_le (le_P1 (ih hw)) (le_P2 (Z_le _))
  | c2 _ _ ih => exact le_P2 (ih hw)

/-- 中の成分が `s` 未満の `w` を文脈に入れても、上限 `s` の条件は受け継がれる。 -/
theorem Fw.put {s} (hC : Fw l L C x κ) (h3 : w ≤ κ) (hw : w < M m) (h : I m β (· < s) w) (hs : w < s) : ∀ {k φ},
    Dn k → k w → G m β k (fun _ => (· < s)) φ x → G m β k (fun _ => (· < s)) φ (C w) := by
  induction hC with
  | nil => exact fun _ hk _ => (G_at hw).2 fun _ => ⟨fun _ => hk, h⟩
  | c1 _ _ hC ih => exact fun hk hk' g => ⟨fun hi => ⟨ih h3 hk hk' (g.1 hi).1, trivial⟩, fun e hM =>
      (g.2 e hM).imp (hk _ _ (le_le (le_P1 (hC.le h3)) (le_P2 (Z_le _)))) (.imp (ih h3 (.lt s) hs) fun _ => trivial)⟩
  | c2 _ hC ih => exact fun hk hk' g => ⟨fun hi => (g.1 hi).imp id (ih h3 hk hk'), fun e hM =>
      (g.2 e hM).imp (hk _ _ (le_P2 (hC.le h3))) (.imp id (ih h3 (.lt s) hs))⟩

theorem Fw.ge (h : Fw l L C x κ) (hκ : P l Z Z ≤ κ) : P l Z Z ≤ x := by
  cases h with
  | nil => exact hκ
  | c1 h | c2 h => exact ge_P h

theorem Fw.size_cap (h : Fw l L C x κ) (X : T) : size (C X) ≤ size x + size X := by
  induction h with
  | nil => exact Nat.le_add_left _ _
  | c1 _ _ _ ih | c2 _ _ ih => simp only [size] at *; omega

theorem Fw.size_lt (h : Fw l L C x κ) (hx : κ < x) : size κ < size x := by
  cases h with
  | nil => exact (irrefl _ hx).elim
  | c1 _ _ h | c2 _ h => have := h.size_le; simp only [size]; omega

/-- `x` と同じ文脈 `C` に `s` を入れたものは、`s` の外側の条件を `x` から受け継ぐ。 -/
theorem hole (hm : m < l) (hF : Fw l L C x κ) : ∀ {φ φ'}, Up φ → (∀ Y, φ' Y → φ Y ∨ ∃ r, φ (C r)) →
    G m β c V φ x → G m β c V (fun t => φ' (C t)) s → G m β c V φ' (C s) := by
  induction hF with
  | nil => exact fun _ _ _ => id
  | c1 ha _ _ ih =>
    exact fun hφ h g g' => ⟨fun hi => ⟨ih hφ.P1 (fun _ => h _) (g.1 hi).1 g', trivial⟩, fun e => nn hm (e ▸ ha)⟩
  | c2 ha _ ih =>
    exact fun hφ h g g' => ⟨fun hi => ⟨mono_φ (fun _ h1 h2 => (h _ h2).elim id fun ⟨_, hr⟩ =>
      hφ _ _ (.inl (lt_P1 h1)) hr) (g.1 hi).1, ih hφ.P2 (fun _ => h _) (g.1 hi).2 g'⟩, fun e => nn hm (e ▸ ha)⟩

theorem G_top : G m β c V φ (M m) := ⟨fun _ => ⟨trivial, trivial⟩, (nq (Nat.lt_succ_self _) ·)⟩

/-- 成分 `q` の中を引数へ下りながら、しきい値の条件を `β` から `β'` へ、上限を `S` から `q` へ取り替える。 -/
theorem chain {β' q} (hN : isNF q) (hq : q < M l) (h : H l β S Tt q) (hX : ∀ {x y C κ}, isNF (P l x y) →
    P l x y ≤ q → size x < size q → S (P l x y) → H l β S β x → Fw (l + 1) Tt C x κ → κ < M l → β' (C (M l)) →
    β (C (M l)) ∧ (S κ → κ ≤ q)) : J l β' q :=
  (G_at hq).2 fun _ => ⟨fun _ => trivial, go _ .refl .refl hN hq h trivial (.inr rfl)⟩
where
  go : ∀ n {κ c}, size κ ≤ n → n ≤ size q → isNF κ → κ < M l → H l β S Tt κ → c κ → κ ≤ q →
      G l β' c (fun _ => (· < q)) Tt κ
  | _, Z, _, _, _, _, _, _, _, _ => trivial
  | n + 1, P i x y, _, hs, hn, hN, hκ, h, hk, hq => by
    simp only [size] at hs
    refine ⟨(nn · (P_M.1 hκ)), fun e _ => ?_⟩
    subst i
    have hy := lt_le hN.2.2.1 hq
    have ⟨h1, h2, h3⟩ := h.2 rfl trivial
    refine ⟨hk, G_iff.2 fun C κ' hF hκ' hL => ?_, go n (by omega) (by omega) hN.2.1 (trans hN.2.2.1 hκ) h3 hy
      (.inl hy)⟩
    have ⟨h4, h5⟩ := hX hN hq (by omega) h1 h2 hF hκ' hL
    have h2 := G_iff.1 h2 C κ' hF hκ' h4
    have := hF.size_le
    have h5 : κ' < q := (total κ' (P l x y)).elim (lt_le · hq) fun h =>
      (h5 (((G_at hκ').1 h2 trivial).1 (le_le (ge_P .refl) h))).resolve_right fun e => by subst e; omega
    exact go n (by omega) (by omega) (hF.nf hN.1) hκ' h2 h5 (.inl h5)

/-- `P l x Z ≤ κ` なら、`x ≤ k < b < C (M l)` となる `k` は成分を通っていくらでも小さくなる。 -/
theorem no_desc (hF : Fw (l + 1) Tt C x κ) (hL : b < C (M l)) (hx : P l x Z ≤ κ) :
    ∀ n {k}, size k < n → H l Tt (· < P l b Z) Tt k → x ≤ k → ¬ k < b
| 0, _, h, _, _ => nomatch h
| n + 1, k, hs, h, h1 => fun h2 => by
  obtain ⟨κ', hF', h3, _, h4⟩ := hF.btw h1 (.inl (trans h2 hL))
  have h4 := h4 (trans h2 hL)
  have hs' := hF'.size_le
  have h3 := le_le hx h3
  obtain ⟨k', y, rfl⟩ := idx_eq (le_le (ge_P .refl) h3) h4
  have ⟨h5, h6, _⟩ := (G_iff.1 h _ _ hF' h4 trivial).2 rfl trivial
  exact no_desc hF hL hx n (by simp only [size] at hs'; omega) h6
    ((le_P.1 h3).resolve_left (Nat.lt_irrefl _) |>.2.imp id And.left) (lt_P1' h5)

/-- `b` の添字 `l` の成分がすべて `P l b Z` 未満なら、`J l (b < ·) b` も成り立つ。 -/
theorem J_good (hN : isNF b) (h : H l Tt (· < P l b Z) Tt b) : J l (b < ·) b := G_iff.2 fun C w hF hw _ =>
  chain (hF.nf hN) hw (G_iff.1 h C w hF hw trivial) fun {_ y _ _} _ hq _ hx h1 hF _ hL => ⟨trivial, fun _ =>
    .inl (lt_le ((total _ _).resolve_right (no_desc hF hL · _ .refl h1 (.inr rfl) (lt_P1' hx)))
      (le_le (le_P2 (Z_le y)) hq))⟩

theorem lt_self {c} : ∀ {x}, isNF x → x < P a b c → x < P a b x
| Z, _, _ => trivial
| P _ _ _, h, h' => h'.imp id (.imp id (.imp id fun h' => ⟨h'.1, h.2.2.1⟩))

/-- 引数を `b` から小さい `X` に取り替えた項。`J` のしきい値を、反例に現れる引数へ下げ続けることはできない。 -/
theorem Node (hN : isNF (P a b Z)) (hX : isNF X) (hlt : X < b) (hT : ∀ γ, X ≤ γ → Tf (J a (γ < ·)) X b)
    (hl : ∀ m, a < m → ∀ s, P m X Z ≤ s → Tf (H m Tt (· < s) Tt) X b) : isNF (P a X Z) := by
  refine ⟨hX, trivial, trivial, fun m hm => J_P.1 (Q.c1 (nn · .refl) (fun _ s hs => hl m hm s hs) .j .top _
    (le_P1 (.inl hlt)) (.inr rfl) (J_P.2 (hN.2.2.2.1 m hm))), Decidable.byContradiction fun hn => ?_⟩
  suffices ∀ γ, X ≤ γ → γ ≤ b → ¬ J a (γ < ·) X from
    this b (.inl hlt) (.inr rfl) (hT b (.inl hlt) b (.inl hlt) (.inr rfl) hN.2.2.2.2)
  intro γ
  induction γ using nf_wf.induction with
  | h _ ih =>
    refine fun hl hle hJ => hn (G_iff.2 fun C w hF hw _ => chain (hF.nf hX) hw (J_leaf hJ hF hw)
      fun {x _ C' κ} hN _ _ _ _ hF hκ hL => ⟨(total _ _).resolve_right fun h => ?_, id⟩)
    have h1 := lt_le (hF.lt hκ) h
    have h2 : J a (x < ·) (C' (M a)) := hole .refl hF .top (fun _ => .inl) hN.2.2.2.2 G_top
    obtain hx | hx := total x X
    · exact hn (hT _ (.inr rfl) _ (.inl hL) (le_le h hle) (mono_β (fun _ => trans hx) h2))
    · exact ih x ⟨hN.1, h1⟩ hx (.inl (lt_le h1 hle)) (hT x hx _ (.inl hL) (le_le h hle) h2)

theorem hi {l'} (hC : Fw l' L C p q) (h : s < M l) (ha : l ≤ a) (m) (hm : a < m) (r) (_ : P m (C s) Z ≤ r) :
    Tf (H m Tt (· < r) Tt) (C s) (C u) :=
  Q.cx hC .top (.triv (lt_le h (ge_P (Nat.lt_of_le_of_lt ha hm)))) (.s r) .top

/-- 文脈の穴を標準形のまま小さくする。 -/
theorem NFcx (hC : Fw l L C p q) (hN : isNF (C u)) (hs : isNF s) (h : s < u) (hl : s < M l)
    (H : ∀ {C}, Cx l L C → L C → ∀ γ, C s ≤ γ → Q l (γ < ·) s u) : isNF (C s) := by
  induction hC with
  | nil => exact hs
  | @c1 a C _ _ _ ha hL hC ih =>
    refine Node hN (ih hN.1) (hC.at.mono h) (fun γ hγ => Q.cx hC (.gt _) ?_ .j .top) (hi hC hl ha)
    obtain h2 | rfl := Nat.lt_or_eq_of_le ha
    · exact .triv (lt_le hl (ge_P h2))
    · exact H hC.at (hL rfl) γ hγ
  | c2 _ hC ih => exact ⟨hN.1, ih hN.2.1, lt_self (ih hN.2.1) (trans (hC.at.mono h) hN.2.2.1), hN.2.2.2⟩

/-- `P l (h (M l)) Z` が `dom` になるための、添字 `l` の節の条件。 -/
abbrev Lm (l : Nat) (h : T → T) : (T → T) → Prop := fun C => h (M l) ≤ C (P l (h (M l)) Z)

theorem Cx.tf (hC : Cx l L C) (hm : m < l) (hφ : Up φ) (g : G m β c V (fun t => φ (C t)) s) :
    Tf (G m β c V φ) (C s) (C X) :=
  fun _ h1 h2 g' => have ⟨_, h, _⟩ := (hC _).btw h1 h2; hole hm h hφ (fun _ => .inl) g' g

/-- 成分を `M l` に取り替えた `x` の中を `C` に沿って下り、添字 `l` の `κ` に着くなら、その道は `x` にもある。 -/
theorem Fw.disj (h : Fw (l + 1) L C' x w) : Fw l L' C (C' (M l)) κ → P l Z Z ≤ κ → κ < M l → C κ ≤ x := by
  have hZ {C} (h : Fw l L' C Z κ) (h1 : P l Z Z ≤ κ) {p : Prop} : p := (not_lt_Z _ (Z_lt (h.ge h1))).elim
  induction h generalizing C <;> intro h h1 h2 <;> cases h
  case nil.nil => exact absurd_le h2 (.inr rfl)
  case nil.c1 h | nil.c2 h | c1.c2 h => exact hZ h h1
  case c1.nil | c2.nil => exact nn ‹_› (P_M.1 h2)
  case c1.c1 ih _ _ _ h => exact le_le (le_P1 (ih h h1 h2)) (le_P2 (Z_le _))
  case c2.c1 h => exact le_le (le_P1 (h.le (.inr rfl))) (le_P2 (Z_le _))
  case c2.c2 ih _ _ h => exact le_P2 (ih h h1 h2)

/-- `C (P l x Z) ≤ x ≤ y ≤ b ≤ C (P l b Z)` となる `y` は、`C` に沿っていくらでも小さくなる。 -/
theorem no_fix (hC : Cx l L C) (h : b ≤ C (P l b Z)) (hx : C (P l x Z) ≤ x) {y} (h1 : x ≤ y) (h2 : y ≤ b) : False := by
  obtain ⟨κ, hF, h3, h4, _⟩ := (hC _).btw (le_le hx h1) (le_le h2 h)
  obtain ⟨e, _, rfl, h5, h6⟩ := btw1 h3 h4
  have : size e < size y := by have := hF.size_le; simp only [size] at this; omega
  exact no_fix hC h hx h5 h6
termination_by size y

/-- `dom` が `Om` になる文脈 `g` は、`dom` に入る標準形 `t` を入れても標準形になる。 -/
theorem NFom (hg : Cx l (Lm l h) g) (hN : isNF (g (P l (h (M l)) Z))) :
    ∀ {t}, isNF t → t < P l (h (M l)) Z → isNF (g t) := fun {t} hs ht => by
  refine NFcx (hg Z) hN hs ht (trans ht (.inl .refl)) fun {C} hC hL γ hγ => ?_
  obtain h0 | h0 := total t (P l Z Z)
  · exact .triv h0
  obtain ⟨t1, t2, rfl⟩ := idx_eq h0 (trans ht (.inl .refl))
  have h1 : t1 < C (P l t1 t2) := (total _ _).resolve_right fun h' =>
    no_fix hC hL (le_le (hC.le (le_P2 (Z_le t2))) h') (.inr rfl) (.inl (lt_P1' ht))
  refine .top (.inl .refl) fun s hs' e h2 h3 g => ?_
  obtain ⟨e1, _, rfl, h4, h5⟩ := btw1 h2 h3
  suffices go : ∀ {y}, isNF y → y ≤ P l t1 t2 → I l (γ < ·) (· < s) y from go hs (.inr rfl)
  intro y
  induction y with
  | Z => exact fun _ _ => trivial
  | P i z y _ ih =>
    refine fun hy h => ⟨(nn · (idx_le h)), fun e _ => ⟨trivial, G_iff.2 fun C' w hF hw hγ' => ?_, ?_⟩⟩
    · subst i
      have hz : z ≤ t1 := ((le_P.1 h).resolve_left (Nat.lt_irrefl _)).2.imp id And.left
      have hz' := le_lt hz h1
      have hws : w < s := by
        obtain h6 | h6 := total e1 (C' (M l))
        · have ⟨κ, h7, h8, _, h9⟩ := hF.btw (le_le hz h4) (.inl h6)
          refine le_lt h8 ((total κ (P l Z Z)).elim (lt_le · (le_le h0 hs')) ?_)
          exact ((G_at (h9 h6)).1 (G_iff.1 (g.2 rfl trivial).2.1 _ _ h7 (h9 h6) hγ') trivial).1
        · have ⟨κ, h7, h8, h9, _⟩ := (hC _).btw (.inl (le_lt hγ hγ')) (le_le h6 (le_le h5 hL))
          exact absurd_le hz' (le_le (hC.le h8) (hF.disj h7 (le_le h0 h8) (le_lt h9 (.inl .refl))))
      exact (G_at hw).2 fun _ => ⟨fun _ => hws, G_mono (fun _ => trans (lt_le hz' hγ)) (fun _ _ _ => trivial)
        (fun _ _ h _ => trans h hws) (fun _ _ => id) ((G_at hw).1 (G_iff.1 hy.2.2.2.2 _ _ hF hw trivial) trivial).2⟩
    · have h := lt_le hy.2.2.1 h
      exact (G_at (trans (trans h ht) (.inl .refl))).2 fun _ => ⟨fun _ => lt_le h hs', ih hy.2.1 (.inl h)⟩

theorem NFmah (hh : Cx (l + 1) Tt h) (hN : isNF (h (M l))) (hs : isNF s) (h1 : s < M l) : isNF (h s) :=
  NFcx (hh Z) hN hs h1 (trans h1 (.inl .refl)) fun _ _ _ _ => .triv h1

theorem NFin (hh : Cx (l + 1) Tt h) (hN : isNF (P l (h (M l)) Z)) (hs : isNF s) (h1 : s < M l)
    (hJ : J l (h s < ·) s) : isNF (P l (h s) Z) :=
  Node hN (NFmah hh hN.1 hs h1) (hh.mono h1) (fun _ hγ => hh.tf .refl .top (mono_β (fun _ => le_lt hγ) hJ))
    (hi (hh Z) h1 .refl)

/-- 基本列の項 `x'` と元の項 `x` の関係。 -/
structure R (x' x : T) : Prop where
  nf : isNF x'
  lt : x' < x
  q : ∀ {m β} [DecidablePred β], Up β → Q m β x' x

theorem R.c1 (hN : isNF (P a b Z)) (hX : isNF X) (lt : X < b)
    (q : ∀ {m β} [DecidablePred β], m ≤ a → Up β → Q m β X b)
    (hl : ∀ m, a < m → ∀ s, P m X Z ≤ s → Tf (H m Tt (· < s) Tt) X b) : R (P a X Z) (P a b Z) where
  nf := Node hN hX lt (fun _ _ => q .refl (.gt _) .j .top) hl
  lt := lt_P1 lt
  q hβ := .c1 (fun hm => q (Nat.le_of_lt hm) hβ) fun e s _ => q (Nat.le_of_eq e.symm) hβ (.s s) hβ

theorem R.c0 (hN : isNF (P a b Z)) (h : R X b) : R (P a X Z) (P a b Z) :=
  .c1 hN h.nf h.lt (fun _ => h.q) fun _ _ s _ => h.q .top (.s s) .top

theorem R.c2 {c c'} (hN : isNF (P a b c)) (h : R c' c) : R (P a b c') (P a b c) where
  nf := ⟨hN.1, h.nf, lt_self h.nf (trans h.lt hN.2.2.1), hN.2.2.2⟩
  lt := lt_P2 h.lt
  q hβ := .cx (.c2 (L := Tt) (κ := Z) .refl .nil) hβ (h.q hβ)

theorem iter_ind {F : T → T} {p q : T → Prop} (h0 : p x ∧ q x) (h : ∀ w, p w → p (F w) ∧ q (F w)) :
    ∀ t, p (iter F x t) ∧ q (iter F x t)
| Z => h0
| P _ _ t => h _ (iter_ind h0 h t).1

/-- 反復の項 `w` が、レベル `m` の条件を `K` に沿う項 `e` から受け継ぐこと。 -/
def It (m : Nat) (K : T → T) (w : T) : Prop := ∀ (l) {L β c S φ e κ}, m < l → Fw l L K e κ → Up φ →
  G m β c S φ e → G m β c S (fun _ => ∃ r, φ (K r)) w

theorem It.z : It m K Z := by unfold It; intros; exact trivial

theorem It.next (h : It m K w) : It m K (K w) := fun l _ _ _ _ _ _ _ hm hF hφ g =>
  hole hm hF hφ (fun _ => .inr) g (h l hm hF hφ g)

theorem It.put {e} (h : It m K w) (hm : m < l) (hF : Fw l L K e κ) (hφ : Up φ)
    (g : G m β c V φ e) : G m β c V φ (K w) :=
  hole hm hF hφ (fun _ => .inl) g (mono_φ (fun _ _ => (⟨_, ·⟩)) (h l hm hF hφ g))

theorem It.tr (h : It m K w) (hK : Cx l L K) (hm : m < l) : Q m β (K w) (K X) :=
  fun _ _ _ _ hφ _ h1 h2 => have ⟨_, h4, _⟩ := (hK _).btw h1 h2; h.put hm h4 hφ

theorem Cx.in (hC : Cx l (Lm l h) C) (hh : Cx (l + 1) Tt h) : Cx l (fun C => h (M l) ≤ C (M l)) fun t =>
    C (P l (h t) Z) :=
  fun X => (hC _).join (fun _ => id) (.c1 .refl (fun _ => .inr rfl) (hh X).low)

/-- `dom` が `Om` になる文脈の条件。 -/
def Omc (l : Nat) (h A E : T → T) : Prop := (Cx l (Lm l h) fun t => A (E t)) ∧ Cx (l + 1) Tt A ∧ Cx l (Lm l h) E ∧
  (∀ Y, E (P l Y Z) < M l) ∧ Cx (l + 1) Tt h

theorem S4 (H : Omc l h A E) (hN : isNF (P l (A (E (P l (h (M l)) Z))) Z)) (hlt : A (E (P l (h (M l)) Z)) < h (M l)) :
    ∀ t, R (P l (A (iter (fun w => E (P l (h w) Z)) (E (P l (h Z) Z)) t)) Z) (P l (A (E (P l (h (M l)) Z))) Z) := by
  have ⟨hg, hA, hE, hM, hh⟩ := H
  let F w := E (P l (h w) Z)
  have hF := hE.in hh
  have hNL : isNF (P l (h (M l)) Z) := (hg _).nf hN.1
  have hZ w : P l Z Z ≤ F w := (hE _).ge (ge_P .refl)
  let p w := isNF (P l (h w) Z) ∧ w < M l ∧ w < F w ∧ (∀ m, m < l → It m F w) ∧
    ∀ β, Up β → ∀ s, w ≤ s → Tf (I l β (· < s)) w (F (M l))
  suffices H : ∀ w, p w → p (F w) ∧ R (P l (A (F w)) Z) (P l (A (F (M l))) Z) from fun t =>
    (iter_ind (q := fun w => R (P l (A w) Z) _) (H Z ⟨NFin hh hNL (s := Z) trivial trivial trivial, trivial,
      Z_lt (hZ Z), fun _ _ => .z, fun _ _ _ _ _ _ _ _ => trivial⟩) H t).2
  intro w ⟨h1, hw, h3, h4, h5⟩
  have hb := hg.mono (lt_P1 (a := l) (c := Z) (c' := Z) (hh.mono hw))
  have hT β (hβ : Up β) s (hs : F w ≤ s) : Tf (I l β (· < s)) (F w) (F (M l)) := fun e h1 h2 g =>
    have h' := lt_le h3 hs
    have ⟨_, h6, h7, _⟩ := (hF _).btw h1 h2
    h6.put h7 hw (h5 β hβ s (.inl h') e (le_le (.inl h3) h1) h2 g) h' .top trivial g
  have hR := R.c1 hN (NFom hg hN.1 h1 (lt_P1 (hh.mono hw))) hb (fun hm hβ => .cx (hA Z) hβ (by
    obtain hm | rfl := Nat.lt_or_eq_of_le hm
    · exact (h4 _ hm).tr hF hm
    · exact .top (hM _) (hT _ hβ))) (hi (hg Z) (s := P l (h w) Z) (.inl .refl) .refl)
  have hX := (hA _).nf hR.nf.1
  refine ⟨⟨NFin hh hNL hX (hM _) (chain (β := (A (F w) < ·)) hX (hM _) (J_leaf hR.nf.2.2.2.2 (hA _) (hM _))
    fun _ _ hs _ h1 hF _ hL => ⟨(total _ _).resolve_right fun h2 => ?_, id⟩), hM _, hF.mono h3, (h4 · · |>.next),
      hT⟩, hR⟩
  have hb := trans hb hlt
  have h2 := le_lt h2 hb
  have ⟨κ, h3, h4, _, h5⟩ := (hh _).btw (.inl hL) (.inl h2)
  have h5 := h5 h2
  have g := G_iff.1 (hole .refl hF (.gt _) (fun _ => .inl) h1 G_top) _ _ h3 h5 hb
  refine (((G_at h5).1 g trivial).1 (le_le (hZ w) h4)).elim (absurd_le · h4) fun e => ?_
  subst e
  have := h3.size_lt (lt_le h5 ((hF.at _).ge (.inr rfl)))
  have := hF.size_cap (M l)
  simp only [size] at *; omega

theorem S2 (hN : isNF (P a b Z)) (h : R b0 b) : ∀ t, R (iter (P a b0) (P a b0 Z) t) (P a b Z) := by
  have h0 := R.c0 hN h
  let p y := isNF y ∧ y < P a b0 y ∧ (∀ m, m < a → It m (P a b0) y) ∧
    ∀ {β s}, y < s → H a β (· < s) β b0 → H a β (· < s) Tt y
  suffices H : ∀ y, p y → p (P a b0 y) ∧ R (P a b0 y) (P a b Z) from fun t =>
    (iter_ind (q := (R · _)) (H Z ⟨trivial, trivial, fun _ _ => .z, fun _ _ => trivial⟩) H t).2
  intro y ⟨h1, h2, h3, h4⟩
  have h1' : isNF (P a b0 y) := ⟨h0.nf.1, h1, h2, h0.nf.2.2.2⟩
  refine ⟨⟨h1', lt_P2 h2, (h3 · · |>.next), fun h hb =>
      ⟨(nn · .refl), fun _ _ => ⟨h, hb, h4 (trans h2 h) hb⟩⟩⟩, h1', lt_P1 h.lt, fun {m _} _ hβ => ?_⟩
  obtain hm | rfl | hm := Nat.lt_trichotomy m a
  · exact fun _ _ k _ hφ e h5 h6 g =>
      (h3 m hm).put (L := Tt) hm (.c2 .refl .nil) hφ (h0.q hβ k hφ e (le_le (le_P2 (Z_le y)) h5) h6 g)
  · refine .top (P_M.2 .refl) fun s hs e h5 h6 g => ?_
    obtain ⟨e1, e2, rfl, h7, h8⟩ := btw1 h5 h6
    have hb := h.q hβ (.s s) hβ e1 h7 h8 (g.2 rfl trivial).2.1
    exact ⟨(nn · .refl), fun _ _ => ⟨trivial, hb, h4 (lt_le h2 hs) hb⟩⟩
  · exact .triv (.inl hm)

/-- 基本列の項がどれも `x` 以上であること。`Om` では `P l (h w) Z` の形の番号だけを見る。 -/
def Ge (x : T) : D → Prop
| .zero => False
| .one y => x ≤ y
| .om f | .Mah _ f => ∀ t, x ≤ f t
| .Om l h A E => ∀ w, x ≤ A (E (P l (h w) Z))

theorem Ge.map {g} (hg : ∀ {z}, x ≤ z → y ≤ g z) : ∀ {d : D}, Ge x d → Ge y (d.map a g)
| .one _, h => hg h
| .om _, h | .Mah .., h => fun t => hg (h t)
| .Om .., h => by dsimp only [D.map]; split <;> exact fun t => hg (h t)

/-- `x < b` なら、`b` の基本列の項は `x` 以上。 -/
def LB (x b : T) : Prop := x < b → Ge x (df b)

theorem LB.z : ∀ {b}, LB Z b
| Z => nofun
| P _ b Z => fun _ => by
  unfold df
  cases df b <;> dsimp only [D.map] <;> (repeat' split) <;> simp [Ge, Z_le]
| P _ _ (P ..) => fun _ => .map (fun _ => Z_le _) (LB.z trivial)

theorem LB.c2 {c} (h : LB x c) : LB (P a b x) (P a b c) := fun k =>
  match c, h (by simpa [lt_P, irrefl] using k) with
  | P .., h => .map le_P2 h

theorem LB.c1 (h : LB x b) : ∀ {c}, LB (P a x Z) (P a b c)
| P .., k => .map (le_le (le_P1 ((k.resolve_left (Nat.lt_irrefl _)).2.imp id And.left)) <| le_P2 ·) (LB.z trivial)
| Z, k => by
  have h := h (lt_P1' k)
  unfold df
  revert h
  cases df b <;> dsimp only <;> (repeat' split) <;> intro h <;> first
    | exact .map le_P1 h
    | exact h.elim
    | exact fun _ => le_P1 (h _)
    | subst a; exact fun _ => le_P1 (h _)
    | intro t; cases t <;> first | exact le_P1 (h _) | exact le_le (le_P1 h) (le_P2 (Z_le _))

theorem Fw.lb (h : Fw l L C x κ) (k : LB w κ) : LB (C w) x := by
  induction h with
  | nil => exact k
  | c1 _ _ _ ih => exact .c1 (ih k)
  | c2 _ _ ih => exact .c2 (ih k)

theorem Cx.split (hC : Cx l L C) (h : y < C X) : y < C Z ∨ ∃ κ, Fw l L C y κ ∧ κ < X :=
  (total y (C Z)).imp id fun h1 => have ⟨κ, h2, _, _, h3⟩ := (hC _).btw h1 (.inl h); ⟨κ, h2, h3 h⟩

theorem Cx.lb (hC : Cx l L C) (h : y < C X) : LB (C Z) y :=
  (hC.split h).elim (fun h h' => absurd_le h' (.inl h)) fun ⟨_, h, _⟩ => h.lb .z

/-- 列 `f` が `y` に追いつくことと、`y` でのバッハマン性。 -/
def B (f : T → T) (y : T) : Prop := (∃ t, y < f t) ∧ ∀ t, LB (f t) y

theorem B.of_lt {f} (h : ∀ t, y < f t) : B f y := ⟨⟨Z, h Z⟩, fun t h' => absurd_le h' (.inl (h t))⟩

theorem Fw.B {f} (h : Fw l L C x κ) (k : B f κ) : B (fun t => C (f t)) x :=
  ⟨k.1.imp fun _ => h.lt, fun t => h.lb (k.2 t)⟩

theorem B.cx {f} (hC : Cx l L C) (h : y < C X) (H : ∀ κ, Fw l L C y κ → κ < X → B f κ) : B (fun t => C (f t)) y :=
  (hC.split h).elim (fun h => .of_lt fun _ => lt_le h (hC.le (Z_le _))) fun ⟨κ, h1, h2⟩ => h1.B (H κ h1 h2)

theorem B.iter {F s} (h : B (fun t => F (iter F s t)) y) (hs : LB s y) : B (iter F s) y :=
  ⟨h.1.elim fun t ht => ⟨P 0 Z t, ht⟩, fun | Z => hs | P _ _ t => h.2 t⟩

/-- 成分がどれも `F (M l)` 未満の `x` に対する、`F` の反復の列。 -/
theorem cof3 {F s} (hF : Cx l L F) (hL : ∀ C, L C → β (C (M l))) (hβ : Up β) (hM : F (M l) < M l)
    (hs : ∀ x, x < F (M l) → LB s x) (hS : ∀ x, S x → x < F (M l)) {x} (hx : x < M l) (h : H l β S Tt x) :
    B (iter F s) x := by
  have hx := (total x (P l Z Z)).elim (lt_le · ((hF _).ge (ge_P l.le_succ))) fun h1 =>
    hS x (((G_at hx).1 h trivial).1 h1)
  refine .iter (.cx hF hx fun κ h2 h3 => ?_) (hs x hx)
  have : size κ < size x := by
    cases h2 with
    | nil => exact (irrefl _ hM).elim
    | c1 _ _ h | c2 _ h => have := h.size_le; simp only [size]; omega
  exact cof3 hF hL hβ hM hs hS h3 (h2.path hβ hL h3 .top trivial h)
termination_by size x

theorem cof1 {f} (h : ∀ y1 y2, isNF (P a y1 y2) → y1 < b → B f y1) : ∀ y, isNF y → y < P a b Z →
    B (fun t => P a (f t) Z) y
| Z, _, _ => .of_lt fun _ => trivial
| P i y1 y2, hy, hl => by
  obtain h1 | ⟨rfl, h1⟩ := lt_P.1 hl
  · exact .of_lt fun _ => .inl h1
  · exact Fw.B (L := Tt) (.c1 .refl (fun _ => trivial) .nil) (h y1 y2 hy (lt_P1' hl))

theorem lt_c2 {c : T} : ∀ {y}, y < P a b c → (∀ c', y < P a b c') ∨ ∃ y2, y = P a b y2 ∧ y2 < c
| Z, _ => .inl fun _ => trivial
| P i y1 y2, h => by
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h
  · exact .inl fun _ => .inl h
  · exact .inl fun _ => lt_P1 h
  · exact .inr ⟨_, rfl, h⟩

theorem cof2 : ∀ {y}, y < P a b y → B (iter (P a b) (P a b Z)) y
| Z, _ => .of_lt fun t => by cases t <;> trivial
| P .., h => (lt_c2 h).elim (fun h => .of_lt fun t => by cases t <;> exact h _) fun ⟨_, e, h⟩ => by
  cases e; exact .iter (Fw.B (L := Tt) (.c2 .refl .nil) (cof2 h)) (.c2 .z)

/-- `df x` の意味。`one`・`om` では、項が標準形で `x` に追いつく。`Mah`・`Om` では、関数が文脈になる。 -/
def Good (x : T) : D → Prop
| .zero => x = Z
| .one x0 => R x0 x ∧ ∀ y, isNF y → y < x → y ≤ x0
| .om f => (∀ t, R (f t) x) ∧ ∀ y, isNF y → y < x → B f y
| .Mah l f => Cx (l + 1) Tt f ∧ x = f (M l)
| .Om l h A E => Omc l h A E ∧ x = A (E (P l (h (M l)) Z))

theorem Good.map (hx : Good x (.Om l h A E)) (hM : ∀ t, g t < M a) (h1 : Cx l (Lm l h) fun t => g (A (E t)))
    (h2 : a ≠ l → Cx (l + 1) Tt fun t => g (A t)) : Good (g x) ((D.Om l h A E).map a g) := by
  obtain ⟨⟨_, _, h3, h4, h5⟩, rfl⟩ := hx
  dsimp only [D.map]
  split
  · subst a; exact ⟨⟨h1, fun _ => .nil, h1, fun _ => hM _, h5⟩, rfl⟩
  · exact ⟨⟨h1, h2 ‹_›, h3, h4, h5⟩, rfl⟩

/-- `P a b Z` で `b = K (M l)`、`a < l` の場合の基本列。 -/
theorem S3 (hN : isNF (P a (K (M l)) Z)) (ha : a < l) (hK : Cx l L K)
    (hK' : ∀ w, isNF w → w < M l → J l Tt w → isNF (K w)) : Good (P a (K (M l)) Z) (.it a l K) := by
  refine ⟨?_, cof1 fun y1 y2 hy h => ?_⟩
  · let p w := isNF w ∧ w < M l ∧ J l Tt w ∧ w < P l (K w) Z ∧ ∀ m, m < l → It m K w
    have H w : p w → R (P a (K w) Z) (P a (K (M l)) Z) := fun ⟨h1, h2, h3, h4, h5⟩ =>
      .c1 hN (hK' w h1 h2 h3) (hK.mono h2) (fun h _ => have h := Nat.lt_of_le_of_lt h ha; (h5 _ h).tr hK h)
        fun m _ s hs => by
        obtain hm | rfl | hm := Nat.lt_trichotomy m l
        · exact (h5 m hm).tr hK hm (.s s) .top
        · exact have h := lt_le h4 hs; fun _ h5 h6 => have ⟨_, hF, h6, _⟩ := (hK _).btw h5 h6
            hF.put h6 h2 (mono_S (fun _ _ => (trans · h)) ((G_at h2).1 h3 trivial).2) h (.lt s) h
        · exact hi (hK Z) h2 .refl m hm s hs
    refine fun t => H _ (iter_ind (p := p) (q := Tt) ⟨?_, trivial⟩ (fun w hw => ⟨?_, trivial⟩) t).1
    · exact ⟨⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩, .inl .refl, J_P.2 trivial,
        lt_P1 (Z_lt ((hK _).ge (.inr rfl))), fun m hm _ _ _ _ _ _ _ _ _ _ _ _ =>
          ⟨fun _ => ⟨trivial, trivial⟩, (nq hm ·)⟩⟩
    · have h1 := (H w hw).nf
      have ⟨_, h2, _, h4, h5⟩ := hw
      exact ⟨⟨h1.1, trivial, trivial, fun m hm => h1.2.2.2.1 m (Nat.lt_trans ha hm), J_good h1.1 (h1.2.2.2.1 l ha)⟩,
        .inl .refl, J_P.2 (h1.2.2.2.1 l ha), lt_P1 (hK.mono h4), fun m hm _ _ _ _ _ _ _ _ hm' hF hφ g =>
          ⟨fun _ => ⟨(h5 m hm).next _ hm' hF hφ g, trivial⟩, (nq hm ·)⟩⟩
  · have hP {L K} (hK : Cx l L K) : Cx l Tt fun w => P l (K w) Z := fun X =>
      .c1 .refl (fun _ => trivial) ((hK X).join (E := id) (fun _ _ => trivial) .nil)
    exact .cx hK h fun κ h1 h2 => cof3 (S := (· < P l y1 Z)) (β := Tt) (hP hK) (fun _ => id) .top (.inl .refl)
      (fun _ => (hP (L := Tt) (K := id) fun _ => .nil).lb) (fun _ => (trans · (lt_P1 h))) h2
      (h1.path .top (fun _ _ => trivial) h2 .top trivial (hy.2.2.2.1 l ha))

theorem good : ∀ {x}, isNF x → Good x (df x)
| Z, _ => rfl
| P a b Z, hN => by
  have ih := good hN.1
  unfold df
  revert ih
  cases df b with
  | zero =>
    rintro rfl
    cases a with
    | zero =>
      exact ⟨⟨trivial, trivial, fun _ => .triv trivial⟩, fun
        | Z, _, _ => .inr rfl
        | P _ _ _, _, h => nomatch idx_lt h⟩
    | succ l => exact ⟨fun _ => .nil, rfl⟩
  | one x0 => exact fun ih => ⟨S2 hN ih.1, fun
    | Z, _, _ => cof2 trivial
    | P .., hy, h => cof2 (h.imp id fun ⟨e, h⟩ =>
      ⟨e, (ih.2 _ hy.1 (h.resolve_right (not_lt_Z _ ·.2))).imp id (⟨·, hy.2.2.1⟩)⟩)⟩
  | om f => exact fun ih => ⟨fun t => .c0 hN (ih.1 t), cof1 fun _ _ hy => ih.2 _ hy.1⟩
  | Mah l f =>
    rintro ⟨hf, rfl⟩
    dsimp only
    split
    · exact S3 (L := Tt) hN ‹_› (fun X => (hf X).low) fun _ hs hw _ => NFmah hf hN.1 hs hw
    split
    · subst a; exact ⟨⟨fun _ => .nil, fun _ => .nil, fun _ => .nil, fun _ => .inl .refl, hf⟩, rfl⟩
    · exact ⟨fun X => .c1 (by omega) (fun _ => trivial) (hf X), rfl⟩
  | Om l h A E =>
    intro hx
    have ⟨⟨hg, hA, hE, hM, hh⟩, h1⟩ := hx
    subst h1
    dsimp only
    split
    · exact S3 hN ‹_› (hg.in hh) fun w hs hw hJ => NFom hg hN.1 (NFin hh ((hg _).nf hN.1) hs hw
        (mono_β (fun _ _ => trivial) hJ)) (lt_P1 (hh.mono hw))
    split
    · obtain ⟨rfl, hlt⟩ := ‹_›
      exact ⟨S4 hx.1 hN hlt, cof1 fun y1 y2 hy h2 => .cx hA h2 fun κ h3 h4 =>
        have hF := hE.in hh
        cof3 hF (fun _ => lt_le (trans h2 hlt)) (.gt _) (hM _) (fun _ => hF.lb) (fun _ => (le_lt · h4))
          (trans h4 (hM _)) (J_leaf hy.2.2.2.2 h3 (trans h4 (hM _)))⟩
    · have h0 : l ≤ a := Nat.le_of_not_lt ‹_›
      have hL e := (total _ _).resolve_left (‹¬ (_ ∧ _)› ⟨e, ·⟩)
      exact hx.map (g := (P a · Z)) (fun _ => .inl .refl) (fun X => .c1 h0 hL (hg X))
        fun h X => .c1 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (fun _ => trivial) (hA X)
| P a b (P i x y), hN => by
  have hl {l κ} {f : T → T} {L} (h : Cx l L f) (e : P i x y = f κ) (hκ : P l Z Z ≤ κ) : l ≤ a :=
    Nat.le_trans (idx_le (e ▸ (h _).ge hκ)) (idx_le (.inl hN.2.2.1))
  have ih := good hN.2.1
  unfold df
  revert ih
  cases df (P i x y) with
  | zero => exact nofun
  | one f => exact fun ih => ⟨.c2 hN ih.1, fun y hy h => (lt_c2 h).elim (.inl <| · _) fun ⟨_, e, h'⟩ => by
      subst e; exact le_P2 (ih.2 _ hy.2.1 h')⟩
  | om f => exact fun ih => ⟨fun t => .c2 hN (ih.1 t), fun y hy h =>
    (lt_c2 h).elim (.of_lt fun _ => · _) fun ⟨_, e, h'⟩ => by
      subst e; exact Fw.B (L := Tt) (.c2 .refl .nil) (ih.2 _ hy.2.1 h')⟩
  | Mah l f => exact fun ⟨hf, hb⟩ => ⟨fun X => .c2 (hl hf hb (.inr rfl)) (hf X), congrArg (P a b) hb⟩
  | Om l h A E =>
    intro hx
    have h0 := hl hx.1.1 hx.2 (ge_P .refl)
    exact hx.map (g := P a b) (fun _ => .inl .refl) (fun X => .c2 h0 (hx.1.1 X))
      fun h X => .c2 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (hx.1.2.1 X)

theorem Fw.big {h C p q} (hC : Fw l (Lm l h) C p q) (h1 : M l ≤ h (M l)) (hN : isNF (C (P l (h (M l)) Z))) :
    ¬ C (P l (h (M l)) Z) < P 0 (M 0) Z := by
  have h0 {a b c} (h : P a b c < P 0 (M 0) Z) : a = 0 := (h.resolve_left (Nat.not_lt_zero _)).1
  induction hC with intro h <;> cases h0 h
  | nil => exact absurd_le (lt_P1' h) h1
  | c1 ha hLa =>
    cases Nat.le_zero.1 ha
    exact absurd_le (lt_P1' h) (le_le h1 (hLa rfl))
  | c2 _ _ ih => exact ih hN.2.1 (trans hN.2.2.1 h)

/-- 添字がすべて `n` 未満の標準形 `x` は、`P n x Z` に包めばどのレベルの条件も満たす。 -/
theorem pad {n} (hx : isNF x) (h : top x ≤ n) : isNF (P l (P n x Z) Z) ∧ ∀ β, J l β (P l (P n x Z) Z) := by
  have ht := top_lt h
  have hS {m β} : ∀ {y φ}, top y ≤ n → H m β (· < P m (P n x Z) Z) φ y := fun {y} => by
    induction y with
    | Z => exact fun _ => trivial
    | P i u v ihu ihv =>
      intro φ h
      simp only [top, Nat.max_le] at h
      exact ⟨fun _ => ⟨ihu h.2.1, ihv h.2.2⟩, fun e _ =>
        ⟨e ▸ lt_P1 (lt_le (top_lt h.2.1) (le_P1 (Z_le _))), ihu h.2.1, ihv h.2.2⟩⟩
  have hB : isNF (P n x Z) := ⟨hx, trivial, trivial, fun _ h => triv (lt_le ht (.inl (.inl h))), triv ht⟩
  have hH {m β φ} : H m β (· < P m (P n x Z) Z) φ (P n x Z) :=
    ⟨fun _ => ⟨hS h, trivial⟩, fun e _ => ⟨e ▸ lt_P1 (lt_le ht (le_P1 (Z_le _))), hS h, trivial⟩⟩
  exact ⟨⟨hB, trivial, trivial, fun _ _ => hH, J_good hB hH⟩, fun _ => J_P.2 hH⟩

/-- 標準形 `x` のすぐ次の標準形。 -/
theorem exists_succ : ∀ {x}, isNF x → ∃ z w, isNF z ∧ x < z ∧ df z = .one w ∧ ∀ {y}, x < y → z ≤ y
| Z, _ => ⟨P 0 Z Z, Z, ⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩, trivial, rfl,
  @fun | P .., _ => ge_P (Nat.zero_le _)⟩
| P a b _, h =>
  have ⟨z, w, h1, h2, h3, h4⟩ := exists_succ h.2.1
  ⟨P a b z, P a b w, ⟨h.1, h1, le_lt (h4 h.2.2.1) (lt_P2 h2), h.2.2.2⟩, lt_P2 h2,
    match z, h3 with | P .., h => congrArg (D.map a (P a b)) h,
    @fun | P .., k => le_P.2 (k.imp id (.imp id (.imp id (.imp id h4))))⟩

/-- 極限 `y` を入れた文脈は、標準形 `z < y` を入れたものの上限。 -/
theorem Cx.cont (hC : Cx l L C) (hx : isNF x) (h : x < C y) (h0 : Z < y) (h1 : ∀ w, df y ≠ .one w) :
    ∃ z, isNF z ∧ z < y ∧ x < C z :=
  (hC.split h).elim (fun h => ⟨Z, trivial, h0, h⟩) fun ⟨_, hF, hy⟩ =>
    have ⟨z, w, h2, h3, h4, h5⟩ := exists_succ (hF.nf hx)
    ⟨z, h2, (h5 hy).resolve_right fun e => h1 w (e ▸ h4), hF.lt h3⟩

end T

/-- 標準形 `a` の基本列は、標準形の項だけを通って `a` に追いつく。 -/
theorem exists_fundStep {a b : T} (ha : isNF a) (hb : isNF b) (h : b < a) :
    ∃ t, Dm a t ∧ isNF (fund a t) ∧ b ≤ fund a t := by
  have hg := good ha
  unfold fund Dm
  revert hg
  cases df a with
  | zero => rintro rfl; exact (not_lt_Z _ h).elim
  | one => exact fun hg => ⟨Z, trivial, hg.1.nf, hg.2 b hb h⟩
  | om => exact fun hg => (hg.2 b hb h).1.imp fun t h => ⟨trivial, (hg.1 t).nf, .inl h⟩
  | Mah =>
    rintro ⟨hf, rfl⟩
    have ⟨z, h1, h2, h3⟩ := hf.cont hb h trivial nofun
    exact ⟨z, h2, NFmah hf ha h1 h2, .inl h3⟩
  | Om l f =>
    rintro ⟨⟨hg, _, _, _, hh⟩, rfl⟩
    have ⟨z, h1, h2, h3⟩ := hg.cont hb h trivial fun w e => by
      have h := good ((hg _).nf ha).1
      unfold df at e
      split at e
      · rename_i k; rw [k] at h; exact not_lt_Z _ (Z_lt (h ▸ (hh _).ge (.inr rfl)))
      all_goals (repeat' split at e) <;> first | cases e | (dsimp only [D.map] at e; split at e <;> cases e)
    exact ⟨z, h2, NFom hg ha h1 h2, .inl h3⟩

/-- 共終数が ω より大きいこと、つまり `Mah` か `Om` の形であること。 -/
def D.Big : D → Prop
| .Mah .. | .Om .. => True
| _ => False

/-- 共終数が ω より大きければ、`fund a` は文脈になる。 -/
theorem T.fund_cx {a : T} : (df a).Big → Cx 0 Tt (fund a) := by
  unfold fund
  fun_induction df a with
  | case3 | case7 => exact fun _ _ => .nil
  | case8 _ _ _ _ e _ _ ih | case11 _ _ _ _ _ _ e _ _ ih =>
    rw [e] at ih
    dsimp only [D.map]
    (try split) <;> exact fun h X => .c1 (Nat.zero_le _) (fun _ => trivial) (ih h X)
  | case12 _ _ c _ ih =>
    revert ih
    cases df c <;> dsimp only [D.map] <;> (try split) <;> first
      | exact fun _ => False.elim
      | exact fun ih h X => .c2 (Nat.zero_le _) (ih h X)
  | _ => exact False.elim

/-- 標準形は基本列で閉じる。`t` の条件が要るのは、共終数が ω より大きいときだけ。 -/
theorem isNF_fund {a t : T} (ha : isNF a) (ht : (df a).Big → isNF t ∧ Dm a t) : isNF (fund a t) := by
  have hg := good ha
  unfold fund Dm at *
  revert hg ht
  cases df a with
  | zero => exact fun _ _ => trivial
  | one => exact fun _ h => h.1.nf
  | om => exact fun _ h => (h.1 t).nf
  | Mah => rintro h ⟨hf, rfl⟩; exact NFmah hf ha (h trivial).1 (h trivial).2
  | Om => rintro h ⟨⟨hg, _⟩, rfl⟩; exact NFom hg ha (h trivial).1 (h trivial).2

theorem fund_mono {a x y : T} (hd : (df a).Big) (h : x < y) : fund a x < fund a y := (fund_cx hd).mono h

/-- `y` が極限なら、`fund a y` は `z < y` での `fund a z` の上限。`Dm a y` なら、`z < y` から `Dm a z` も出る。 -/
theorem fund_cont {a x y : T} (hd : (df a).Big) (hx : isNF x) (h0 : df y ≠ .zero) (h1 : ∀ w, df y ≠ .one w)
    (h : x < fund a y) : ∃ z, (isNF z ∧ z < y) ∧ x < fund a z :=
  have ⟨z, h2, h3, h4⟩ := (fund_cx hd).cont hx h ((Z_le y).resolve_right fun e => h0 (e ▸ rfl)) h1
  ⟨z, ⟨h2, h3⟩, h4⟩

/-- バッハマン性。`df b` が `.Om` でなければ `u = Z` でよい。`.Om` のときは番号に下限が要る。 -/
theorem bachmann {a b t u : T} {f : T → T} (ha : isNF a) (hb : isNF b) (hd : df a = .om f) (h1 : fund a t < b)
    (h2 : b < a) (hu : ∀ l h A E, df b = .Om l h A E → P l (h Z) Z ≤ u) : fund a t ≤ fund b u := by
  simp only [fund, hd] at h1 ⊢
  have h := ((hd ▸ good ha).2 b hb h2).2 t h1
  have hg := good hb
  split <;> rename_i e <;> rw [e] at h hg <;> first
    | exact h.elim
    | exact h
    | exact h u
    | exact le_le (h Z) (hg.1.1.le (hu _ _ _ _ e))

/-- 基本列の項はもとの項より小さい。可算な標準形の `dom` は `Mah`・`Om` にならず、項は標準形で、もとの項に追いつく。 -/
theorem T.fund_spec {s : T} (hs : isNF s) : (∀ t, Dm s t → fund s t < s) ∧ (s < P 0 (M 0) Z →
    (∀ t, isNF (fund s t) ∧ fund s t ≤ s) ∧ ∀ x, isNF x → x < s → ∃ t, Dm s t ∧ x ≤ fund s t) := by
  have H : (∀ t, Dm s t → fund s t < s) ∧ (s < P 0 (M 0) Z → ∀ t, isNF (fund s t) ∧ fund s t ≤ s) := by
    have hg := good hs
    unfold fund Dm
    revert hg
    cases df s with
    | zero => rintro rfl; exact ⟨nofun, fun _ _ => ⟨trivial, .inr rfl⟩⟩
    | one => exact fun h => ⟨fun _ _ => h.1.lt, fun _ _ => ⟨h.1.nf, .inl h.1.lt⟩⟩
    | om => exact fun h => ⟨fun t _ => (h.1 t).lt, fun _ t => ⟨(h.1 t).nf, .inl (h.1 t).lt⟩⟩
    | Mah l => exact fun ⟨hf, e⟩ => ⟨fun _ h => e ▸ hf.mono h, fun h => absurd_le h (e ▸ le_le (t := M l)
        (.inl (.inl l.succ_pos)) ((hf _).ge (.inr rfl)))⟩
    | Om =>
      rintro ⟨⟨hg, _, _, _, hh⟩, rfl⟩
      exact ⟨fun _ h => hg.mono h, fun h => ((hg Z).big ((hh _).ge (.inr rfl)) hs h).elim⟩
  exact H.imp id fun h k => ⟨h k, fun x hx hl => (exists_fundStep hs hx hl).imp fun _ h => ⟨h.1, h.2.2⟩⟩

instance decNF : ∀ x, Decidable (isNF x)
| Z => .isTrue trivial
| P a b c =>
  have := decNF b; have := decNF c
  have : Decidable (∀ l, a < l → H l Tt (· < P l b Z) Tt b) := decidable_of_iff (∀ l, l < top b → a < l → _)
    ⟨fun h l hl => (Nat.lt_or_ge l (top b)).elim (h l · hl) (triv <| top_lt ·), fun h l _ => h l⟩
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- 基本列を計算しない、標準形の有限の判定。 -/
def isNF.check (x : T) : Bool := decide (isNF x)

#print axioms T.fund_spec
#print axioms exists_fundStep
#print axioms isNF_fund
#print axioms fund_mono
#print axioms fund_cont
#print axioms bachmann

end SideMushroom
