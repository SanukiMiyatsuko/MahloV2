import MahloV2.SideMushroom.isOT
import MahloV2.SideMushroom.Stack

/-! 新しい ocf-mahlo の可算な標準形から、SideMushroom の可算な標準形への狭義単調な写像 `ofMahlo`
（`ofMahlo_isOT`・`ofMahlo_lt`）。

番号の上限 `b` を決めた写像 `F b` を先に作る。階 `m + 1` の主要項 `x` は `P m (key) Z` に写す。
`key` は `Stack.lean` の列 `stk x` の値で、列の辞書式の大小が同じ階の項の大小に一致する（`stk_lt`）。
項目の引数の中の階 `m + 1` 以下の部分（葉）は、`x` の値より大きいことがあるので、そのまま引数に入れられない。
そこで、前の項目の `Ψ` に対応する葉 `w` を、それを含む節の値が葉以下になる位置から先で足す（`clo`）。
標準形の条件は大きさの帰納で示す（`Lv.key_nf`・`Lv.key_H`・`Lv.key_J`・`main`）。
最後に、可算な標準形では番号の上限が先頭の項で決まることを使って、`b` ごとの写像をつなぐ（`ofMahlo`）。 -/

namespace SideMushroom

namespace Of

open T
open MahloOCF (Tm Ent Lt WNF lev hb Al Ok Cl nb stk en par dl eLt LLt oLt)

variable {a a' b i j k l m n s t : Nat} {c d p q r u v w x y z q' r' w' x' y' z' θ S S' : T}

/-! ## 和 -/

def ap : T → T → T
  | Z, y => y
  | P i q r, y => P i q (ap r y)

/-- 引数の列の先頭だけを残したもの -/
def hp : T → T
  | Z => Z
  | P i q _ => P i q Z

/-- 標準形の和（`y` の先頭より小さい末尾を落としてからつなぐ） -/
def sadd : T → T → T
  | Z, y => y
  | P i q r, y => if P i q Z < hp y then y else P i q (sadd r y)

theorem ap_Z : ap x Z = x := by induction x <;> simp [ap, *]
theorem ap_assoc : ap (ap x y) z = ap x (ap y z) := by induction x <;> simp [ap, *]
theorem ap_lt (h : y < z) : ap x y < ap x z := by
  induction x with
  | Z => exact h
  | P _ _ _ _ ih => exact lt_P2 ih
theorem ap_le (h : y ≤ z) : ap x y ≤ ap x z := h.imp ap_lt (congrArg _)
theorem ap_lt_iff : ap x y < ap x z ↔ y < z :=
  ⟨fun h => (total y z).resolve_right fun k => absurd_le h (ap_le k), ap_lt⟩

theorem hp_lt (h : hp x < hp y) : x < y := by
  cases x <;> cases y
  · exact h
  · trivial
  · exact h
  · exact h.imp id (.imp id (·.elim .inl fun h => (irrefl _ h.2).elim))

theorem hp_le (h : x ≤ y) : hp x ≤ hp y := (total (hp x) (hp y)).elim .inl fun k => k.elim (fun k => absurd_le (hp_lt k) h) (.inr ·.symm)

theorem hp_le_self : hp x ≤ x := by cases x <;> first | exact .inr rfl | exact le_P2 (Z_le _)

theorem lt_hp : P i q Z < hp y → P i q r < y := fun h => hp_lt (x := P i q r) h

theorem P_lt (h : i < j) : P i q r < P j q' r' := .inl h

theorem sadd_Z : sadd x Z = x := by
  induction x with
  | Z => rfl
  | P i q r _ ih => rw [sadd, ite_eq_right (c := P i q Z < hp Z) (not_lt_Z _), ih]

theorem sadd_lt (h : y < z) : sadd x y < sadd x z := by
  induction x with
  | Z => exact h
  | P i q r _ ih =>
    rw [sadd, sadd]
    split
    · rw [ite_eq_left (lt_le ‹_› (hp_le (.inl h)))]; exact h
    · split
      · exact lt_hp ‹_›
      · exact lt_P2 ih

theorem sadd_le_r (h : y ≤ z) : sadd x y ≤ sadd x z := h.imp sadd_lt (congrArg _)

theorem le_sadd_l : x ≤ sadd x y := by
  induction x with
  | Z => exact Z_le _
  | P i q r _ ih =>
    rw [sadd]
    split
    · exact .inl (lt_hp ‹_›)
    · exact le_P2 ih

theorem lt_sadd_l (h : y ≠ Z) : x < sadd x y :=
  le_lt (.inr sadd_Z.symm) (sadd_lt ((Z_le y).resolve_right h.symm))

theorem tail_le (h : isNF (P i q r)) : hp r ≤ P i q Z :=
  (total (hp r) (P i q Z)).elim .inl fun k => k.elim (fun k => absurd_le (lt_hp k) (.inl h.2.2.1)) (.inr ·.symm)

theorem hp_sadd (h : ¬ P i q Z < hp y) (h' : hp r ≤ P i q Z) : hp (sadd r y) ≤ P i q Z := by
  cases r with
  | Z => exact (total _ _).resolve_left h
  | P =>
    rw [sadd]
    split
    · exact (total _ _).resolve_left h
    · exact h'

theorem lt_of_hp (h : hp x ≤ P i q Z) (hx : isNF x) : x < P i q x := by
  cases x with
  | Z => trivial
  | P j u v =>
    obtain h | h := h
    · exact h.imp id (.imp id (·.elim .inl fun h => (irrefl _ h.2).elim))
    · cases h; exact lt_P2 hx.2.2.1

theorem sadd_nf (hx : isNF x) (hy : isNF y) : isNF (sadd x y) := by
  induction x with
  | Z => exact hy
  | P i q r _ ih =>
    rw [sadd]
    split
    · exact hy
    · exact ⟨hx.1, ih hx.2.1, lt_of_hp (hp_sadd ‹_› (tail_le hx)) (ih hx.2.1), hx.2.2.2⟩

theorem le_sadd_r (hy : isNF y) : y ≤ sadd x y := by
  induction x with
  | Z => exact .inr rfl
  | P i q r _ ih =>
    rw [sadd]
    split
    · exact .inr rfl
    · cases y with
      | Z => exact Z_le _
      | P j u v =>
        obtain h | h := (total _ _).resolve_left ‹¬ P i q Z < hp (P j u v)›
        · exact .inl (lt_hp (y := P i q _) h)
        · cases h; exact le_P2 (le_le (.inl hy.2.2.1) ih)

theorem sadd_le_l (h : x ≤ z) (hx : isNF x) (hz : isNF z) (hy : isNF y) : sadd x y ≤ sadd z y := by
  induction x generalizing z with
  | Z => exact le_sadd_r hy
  | P i q r _ ih =>
    cases z with
    | Z => exact absurd_le (s := Z) (t := P i q r) trivial h
    | P i' q' r' =>
      have h1 := hp_le h
      rw [sadd]
      split
      · exact le_sadd_r hy
      · rename_i h3
        rw [sadd, ite_eq_right (c := P i' q' Z < hp y) fun k => h3 (le_lt h1 k)]
        obtain h2 | h2 := h1
        · exact .inl (h2.imp id (.imp id (·.elim .inl fun h => (irrefl _ h.2).elim)))
        · cases h2; exact le_P2 (ih (by simpa [le_P, irrefl] using h) hx.2.1 hz.2.1)

theorem sadd_idx (hx : x < P n Z Z) (hy : y < P n Z Z) : sadd x y < P n Z Z := by
  cases x with
  | Z => exact hy
  | P => rw [sadd]; split <;> first | exact hy | exact .inl (idx_lt hx)

theorem ap_idx (hx : x < P n Z Z) (hy : y < P n Z Z) : ap x y < P n Z Z := by
  cases x with
  | Z => exact hy
  | P => exact .inl (idx_lt hx)

/-- 加法的主数より小さいものどうしの和 -/
theorem sadd_prin (hx : x < P i q Z) (hy : y < P i q Z) : sadd x y < P i q Z := by
  cases x with
  | Z => exact hy
  | P =>
    rw [sadd]; split
    · exact hy
    · exact hx.imp id (.imp id (·.elim .inl fun h => (not_lt_Z _ h.2).elim))

theorem sadd_assoc : sadd (sadd x y) z = sadd x (sadd y z) := by
  induction x with
  | Z => rfl
  | P i q r _ ih =>
    rw [sadd]
    split <;> rename_i h
    · rw [sadd, ite_eq_left]
      exact lt_le h (hp_le le_sadd_l)
    · have h0 := (total _ _).resolve_left h
      rw [sadd, sadd, ih]
      split <;> rename_i h'
      · have h1 : sadd y z = z := by
          cases y with
          | Z => rfl
          | P j u v => rw [sadd, ite_eq_left (c := P j u Z < hp z) (le_lt h0 h')]
        rw [h1, ite_eq_left h']
      · rw [ite_eq_right]
        intro k
        refine h' (lt_le k ?_)
        cases y with
        | Z => exact .inr rfl
        | P j u v =>
          rw [sadd] at k ⊢
          split at k <;> rename_i h2
          · rw [ite_eq_left h2]; exact .inr rfl
          · exact absurd_le k h0

/-! ## 写像 -/

instance (s t : T) : Decidable (s ≤ t) := inferInstanceAs (Decidable (_ ∨ _))

/-- `(b, w)` の列（新しいものが先頭）のうち、`P m b Z ≤ v` となる最初の `w` -/
def cz (m : Nat) : List (T × T) → T → T
  | [], _ => Z
  | (p, w) :: Θ, v => if P m p Z ≤ v then w else cz m Θ v

abbrev clo (m : Nat) (Θ : List (T × T)) (v : T) : T := sadd (cz m Θ v) v

def zc : List (T × T) → T
  | [] => Z
  | (_, w) :: _ => w

/-- 段 `m` の目盛り。項目には `uu + 1` から `uu + 3`、`Ψ` の引数には `uu + 4` を使う -/
abbrev uu (b m : Nat) : Nat := 4 * (b - m) + b

section
variable (b m : Nat) (E : Nat → (Tm → T) → Tm → T) (g : Tm → T)

/-- `Ψ` の引数 `a` に対応する葉 -/
abbrev hh (a : Tm) : T := P m (P (uu b m + 4) (E (m + 1) g a) Z) Z
abbrev wl (Θ : List (T × T)) (a : Tm) : T := sadd (zc Θ) (hh b m E g a)

/-- 項目の葉より前の部分。葉を入れて使う -/
abbrev xd (Θ : List (T × T)) (e : Ent) : T → T := P (uu b m + 1 + e.t) (E (m + 1) (fun u => clo m Θ (g u)) e.d)

def it (Θ : List (T × T)) (e : Ent) : T :=
  match e.o with
  | none => xd b m E g Θ e (M m)
  | some a => xd b m E g Θ e (wl b m E g Θ a)

def nx (θ : T) (Θ : List (T × T)) (e : Ent) : List (T × T) :=
  match e.o with
  | none => Θ
  | some a => (ap θ (P (uu b m + 3) (xd b m E g Θ e Z) Z), wl b m E g Θ a) :: Θ

/-- 項目の列の値。`θ` と `Θ` は前の項目から決まるもの -/
def ky (θ : T) (Θ : List (T × T)) : List Ent → T
  | [] => Z
  | e :: s => P (uu b m + 3) (it b m E g Θ e) (ky (ap θ (P (uu b m + 3) (it b m E g Θ e) Z)) (nx b m E g θ Θ e) s)

/-- 列 `c` まで進んだときの `θ` と `Θ` -/
def st (θ : T) (Θ : List (T × T)) : List Ent → T × List (T × T)
  | [] => (θ, Θ)
  | e :: s => st (ap θ (P (uu b m + 3) (it b m E g Θ e) Z)) (nx b m E g θ Θ e) s

end

def tl : Tm → Tm
  | .plus _ z => z
  | _ => .zero

/-- 番号の上限を `b` とした写像。階が `n` 以下の項の値は `ρ` が決める。最初の引数は再帰の深さ -/
def F0 (b : Nat) : Nat → Nat → (Tm → T) → Tm → T
  | 0, _, _, _ => Z
  | s + 1, n, ρ, x =>
    if lev x ≤ n then ρ x
    else if MahloOCF.isPrincipal x = true then P (lev x - 1) (ky b (lev x - 1) (F0 b s) (F0 b s n ρ) Z [] (stk x)) Z
    else ap (F0 b s n ρ (MahloOCF.hd x)) (F0 b s n ρ (tl x))

def F (b n : Nat) (ρ : Tm → T) (x : Tm) : T := F0 b x.size n ρ x

variable {E E' : Nat → (Tm → T) → Tm → T} {g g' ρ ρ' : Tm → T} {Θ Θ' : List (T × T)} {e f : Ent} {σ τ : List Ent}
  {A B C D : Tm}

theorem ky_congr (h1 : ∀ e, e ∈ σ → ∀ Θ, E (m + 1) (fun u => clo m Θ (g u)) e.d = E' (m + 1) (fun u => clo m Θ (g' u)) e.d)
    (h2 : ∀ e, e ∈ σ → ∀ a, e.o = some a → E (m + 1) g a = E' (m + 1) g' a) :
    ky b m E g θ Θ σ = ky b m E' g' θ Θ σ := by
  induction σ generalizing θ Θ with
  | nil => rfl
  | cons e s ih =>
    have h1' := h1 e List.mem_cons_self
    have h2' := h2 e List.mem_cons_self
    have hi : it b m E g Θ e = it b m E' g' Θ e ∧ nx b m E g θ Θ e = nx b m E' g' θ Θ e := by
      unfold it nx
      split <;> rename_i a h
      · simp only [xd]; rw [h1']; exact ⟨rfl, trivial⟩
      · simp only [wl, hh, xd]; rw [h1', h2' _ h]; exact ⟨rfl, rfl⟩
    rw [ky, ky, hi.1, hi.2, ih (fun e h => h1 e (List.mem_cons_of_mem _ h)) (fun e h => h2 e (List.mem_cons_of_mem _ h))]

/-- 項目の中身が、番号 `b` 以下・大きさ `s` 以下の標準形であること -/
def eO (b s : Nat) (e : Ent) : Prop := Ok b s e.d ∧ ∀ a, e.o = some a → Ok b s a

theorem stk_eO {x : Tm} (h : Ok b (s + 1) x) (hf : e ∈ stk x) : eO b s e :=
  MahloOCF.stk_all (Q := Ok b (s + 1)) (fun _ h n _ => (h.node n).2.2.mono (Nat.le_succ _))
    (fun _ h n => have h := h.node n; ⟨h.1, h.2.1⟩) h hf

theorem nb_of {x : Tm} (hx : WNF x) (h : n < lev x) (h' : ∀ y z, x ≠ .plus y z) : nb x ∨ ∃ k, x = .M k := by
  cases x with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | M k => exact .inr ⟨k, rfl⟩
  | plus y z => exact (h' y z rfl).elim
  | _ => exact .inl trivial

theorem F0_leaf {x : Tm} (h : lev x ≤ n) : F0 b (s + 1) n ρ x = ρ x := by rw [F0, ite_eq_left h]

theorem F0_plus (h : n < lev A) : F0 b (s + 1) n ρ (.plus A B) = ap (F0 b s n ρ A) (F0 b s n ρ B) := by
  rw [F0, ite_eq_right (Nat.not_le_of_lt h : ¬ lev (.plus A B) ≤ n),
    ite_eq_right nofun]; rfl

theorem F0_node {x : Tm} (h : m + 1 = lev x) (hn : n ≤ m) (hp : MahloOCF.isPrincipal x = true) : F0 b (s + 1) n ρ x =
    P m (ky b m (F0 b s) (F0 b s n ρ) Z [] (stk x)) Z := by
  rw [F0, ite_eq_right (by omega : ¬ lev x ≤ n), ite_eq_left hp, ← h]; rfl

theorem cl_wnf : Cl WNF := ⟨WNF.zero, fun _ hs h => MahloOCF.predT_WNF h hs⟩

theorem cl_up {P : Tm → Prop} (hC : Cl P) : Cl fun u => WNF u ∧ u.size ≤ s + 1 ∧ Al n P u where
  z := ⟨WNF.zero, Nat.succ_le_succ (Nat.zero_le _), hC.z⟩
  p _ hs h := ⟨MahloOCF.predT_WNF h.1 hs, by have := MahloOCF.size_predT_of_isSucc hs; have := h.2.1; omega,
    Al.pred hC.p h.1 hs h.2.2⟩

theorem al_wnf {P : Tm → Prop} {x : Tm} (hx : WNF x) (hs : x.size ≤ s) (hm : n ≤ m) (h : Al n P x) :
    Al m (fun u => WNF u ∧ u.size ≤ s ∧ Al n P u) x :=
  ((Al.of (b := hb x) (n := m) ⟨hx, Nat.le_refl _, hs⟩).and (h.up hm)).imp fun _ h => ⟨h.1.1.w, h.1.1.s, h.2⟩

/-- 列の項目の中身。大きさは `x` 未満 -/
theorem ents {P : Tm → Prop} (hC : Cl P) {x : Tm} (hx : Ok b (s + 1) x) (hn : n < lev x) (h : Al n P x) (he : e ∈ stk x) :
    e.t ≤ 2 ∧ (Ok b s e.d ∧ Al n P e.d) ∧ ∀ a, e.o = some a → Ok b s a ∧ Al n P a :=
  MahloOCF.stk_all (Q := fun u => Ok b (s + 1) u ∧ n < lev u ∧ Al n P u)
    (R := fun e => e.t ≤ 2 ∧ (Ok b s e.d ∧ Al n P e.d) ∧ ∀ a, e.o = some a → Ok b s a ∧ Al n P a)
    (fun u ⟨h1, h2, h3⟩ nu h0 => ⟨(h1.node nu).2.2.mono (Nat.le_succ _),
      ((MahloOCF.par_spec h1.w nu).resolve_left h0).2.2.1 ▸ h2, (Al.node hC h1.w nu h2 h3).2.2 h0⟩)
    (fun u ⟨h1, h2, h3⟩ nu => by
      have h4 := h1.node nu
      have h5 := Al.node hC h1.w nu h2 h3
      refine ⟨?_, ⟨h4.1, h5.1⟩, fun a e => ⟨h4.2.1 a e, h5.2.1 a e⟩⟩
      cases u with
      | Psi π a => cases π <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
      | Om => exact Nat.le_succ _
      | Xi => exact Nat.le_refl _
      | _ => exact nu.elim)
    ⟨hx, hn, h⟩ he

theorem F0_congr {P : Tm → Prop} (hC : Cl P) (hP : ∀ u, P u → ρ u = ρ' u) {x : Tm} (hx : WNF x) (hs : x.size ≤ s)
    (ht : x.size ≤ t) (h : Al n P x) : F0 b s n ρ x = F0 b t n ρ' x := by
  induction s generalizing t n ρ ρ' P x with
  | zero => have := MahloOCF.Tm.size_pos x; omega
  | succ s ih =>
    obtain _ | t := t
    · have := MahloOCF.Tm.size_pos x; omega
    by_cases hn : lev x ≤ n
    · rw [F0_leaf hn, F0_leaf hn]; exact hP _ ((Al.self hn).1 h)
    have hn := Nat.lt_of_not_le hn
    by_cases hp : MahloOCF.isPrincipal x = true
    · have hl : lev x - 1 + 1 = lev x := by omega
      have hm : n ≤ lev x - 1 := by omega
      rw [F0_node hl hm hp, F0_node hl hm hp]
      congr 1
      obtain nx | ⟨k, rfl⟩ := MahloOCF.nb_or_M hp
      · obtain ⟨r, hr⟩ : ∃ r, x.size = r + 2 := by
          have := MahloOCF.size_par nx; have := MahloOCF.Tm.size_pos (par x); exact ⟨x.size - 2, by omega⟩
        have hC' := cl_up (n := n) (s := r) hC
        have h1 : ∀ u, WNF u ∧ u.size ≤ r + 1 ∧ Al n P u → F0 b s n ρ u = F0 b t n ρ' u := fun u ⟨h1, h2, h3⟩ =>
          ih hC hP h1 (by omega) (by omega) h3
        have h2 := fun e he => (ents (e := e) hC (b := hb x) (s := r + 1) ⟨hx, Nat.le_refl _, Nat.le_of_eq hr⟩ hn h he).2
        refine ky_congr (fun e he Θ => ?_) fun e he a ha => ?_
        · have ⟨⟨h3, _, h4⟩, h5⟩ := (h2 e he).1
          exact ih hC' (fun u hu => by rw [h1 u hu]) h3 (by omega) (by omega) (al_wnf h3 h4 (by omega) h5)
        · have ⟨⟨h3, _, h4⟩, h5⟩ := (h2 e he).2 a ha
          exact ih hC' h1 h3 (by omega) (by omega) (al_wnf h3 h4 (by omega) h5)
      · rw [MahloOCF.stk_M]; rfl
    · cases x with
      | zero => exact absurd hn (Nat.not_lt_zero _)
      | plus y z =>
        have ⟨h1, h2⟩ := h.2 hn
        have hn : n < lev y := hn
        simp only [MahloOCF.Tm.size] at hs ht
        rw [F0_plus hn, F0_plus hn, ih (t := t) hC hP hx.plus.1 (by omega) (by omega) h1,
          ih (t := t) hC hP hx.plus.2.1 (by omega) (by omega) h2]
      | _ => exact (hp rfl).elim

theorem al_true : ∀ {x : Tm}, Al n (fun _ => True) x
  | .zero | .M _ => by simp [Al]
  | .plus _ _ | .Psi _ _ => ⟨fun _ => trivial, fun _ => ⟨al_true, al_true⟩⟩
  | .Om _ | .Xi _ _ => ⟨fun _ => trivial, fun _ => al_true⟩

theorem F0_eq {x : Tm} (hx : WNF x) (hs : x.size ≤ s) : F0 b s n ρ x = F b n ρ x :=
  F0_congr (P := fun _ => True) ⟨trivial, fun _ _ _ => trivial⟩ (fun _ _ => rfl) hx hs (Nat.le_refl _) al_true

theorem F_congr {P : Tm → Prop} (hC : Cl P) (hP : ∀ u, P u → ρ u = ρ' u) {x : Tm} (hx : WNF x) (h : Al n P x) :
    F b n ρ x = F b n ρ' x := F0_congr hC hP hx (Nat.le_refl _) (Nat.le_refl _) h

theorem F_leaf {x : Tm} (h : lev x ≤ n) : F b n ρ x = ρ x := by
  obtain ⟨s, hs⟩ : ∃ s, x.size = s + 1 := ⟨x.size - 1, by have := MahloOCF.Tm.size_pos x; omega⟩
  rw [F, hs, F0_leaf h]

theorem F_plus (hx : WNF (.plus A B)) (h : n < lev A) : F b n ρ (.plus A B) = ap (F b n ρ A) (F b n ρ B) := by
  rw [F, MahloOCF.Tm.size, F0_plus h, F0_eq hx.plus.1 (Nat.le_add_right _ _), F0_eq hx.plus.2.1 (Nat.le_add_left _ _)]

/-- 階が `m + 1` の和でない項の値の中身 -/
abbrev kF (b m : Nat) (g : Tm → T) (θ : T) (Θ : List (T × T)) (σ : List Ent) : T := ky b m (F b) g θ Θ σ

theorem F_node {x : Tm} (hx : WNF x) (h : m + 1 = lev x) (hn : n ≤ m) (hp : MahloOCF.isPrincipal x = true) :
    F b n ρ x = P m (kF b m (F b n ρ) Z [] (stk x)) Z := by
  obtain nx | ⟨k, rfl⟩ := MahloOCF.nb_or_M hp
  · obtain ⟨r, hr⟩ : ∃ r, x.size = r + 2 := by
      have := MahloOCF.size_par nx; have := MahloOCF.Tm.size_pos (par x); exact ⟨x.size - 2, by omega⟩
    rw [F, hr, F0_node h hn hp]
    congr 1
    have hO : Ok (hb x) (r + 2) x := ⟨hx, Nat.le_refl _, Nat.le_of_eq hr⟩
    have h1 : ∀ u, WNF u ∧ u.size ≤ r + 1 ∧ Al n (fun _ => True) u → F0 b (r + 1) n ρ u = F b n ρ u := fun u hu =>
      F0_eq hu.1 hu.2.1
    have hC := cl_up (n := n) (s := r) (P := fun _ => True) ⟨trivial, fun _ _ _ => trivial⟩
    refine ky_congr (fun e he Θ => ?_) fun e he a ha => ?_
    · have h2 := (stk_eO hO he).1
      exact F0_congr hC (fun u hu => by rw [h1 u hu]) h2.w h2.s (Nat.le_refl _) (al_wnf h2.w h2.s (by omega) al_true)
    · have h2 := (stk_eO hO he).2 a ha
      exact F0_congr hC h1 h2.w h2.s (Nat.le_refl _) (al_wnf h2.w h2.s (by omega) al_true)
  · rw [F, MahloOCF.Tm.size, F0_node h hn hp, MahloOCF.stk_M]; rfl

/-! ## 葉の値と添字の上限 -/

/-- 階が `n` 以下の項の値 `ρ` の条件（番号 `b` 以下、大きさ `s` 以下の標準形について） -/
structure Gd (b s n : Nat) (ρ : Tm → T) : Prop where
  z : ρ .zero = Z
  nf : ∀ {u}, Ok b s u → lev u ≤ n → isNF (ρ u) ∧ ρ u < P n Z Z
  lt : ∀ {u v}, Ok b s u → Ok b s v → lev v ≤ n → Lt u v → ρ u < ρ v

/-- `Θ` の条件 -/
def Tg (m : Nat) : List (T × T) → Prop
  | [] => True
  | (_, w) :: Θ => (isNF w ∧ w < P (m + 1) Z Z) ∧ (∀ p, p ∈ Θ → p.2 ≤ w) ∧ Tg m Θ

theorem Tg.zc (h : Tg m Θ) : (isNF (Of.zc Θ) ∧ Of.zc Θ < P (m + 1) Z Z) ∧
    ∀ p, p ∈ Θ → p.2 ≤ Of.zc Θ := by
  cases Θ with
  | nil => exact ⟨⟨trivial, trivial⟩, nofun⟩
  | cons a Θ => exact ⟨h.1, fun p hp => (List.mem_cons.1 hp).elim (fun e => .inr (e ▸ rfl)) (h.2.1 p)⟩

theorem cz_mem : cz m Θ v = Z ∨ ∃ p, p ∈ Θ ∧ p.2 = cz m Θ v ∧ P m p.1 Z ≤ v := by
  induction Θ with
  | nil => exact .inl rfl
  | cons a Θ ih =>
    rw [cz]
    split
    · exact .inr ⟨a, List.mem_cons_self, rfl, ‹_›⟩
    · exact ih.imp id fun ⟨p, h, h'⟩ => ⟨p, List.mem_cons_of_mem _ h, h'⟩

theorem Tg.nf (h : Tg m Θ) : ∀ {p}, p ∈ Θ → isNF p.2 ∧ p.2 < P (m + 1) Z Z := by
  induction Θ with
  | nil => nofun
  | cons a Θ ih => exact fun hp => (List.mem_cons.1 hp).elim (fun e => e ▸ h.1) (ih h.2.2)

theorem Tg.cz (h : Tg m Θ) : isNF (cz m Θ v) ∧ cz m Θ v < P (m + 1) Z Z ∧ cz m Θ v ≤ Of.zc Θ := by
  obtain e | ⟨p, hp, e, _⟩ := cz_mem (m := m) (Θ := Θ) (v := v)
  · rw [e]; exact ⟨trivial, trivial, Z_le _⟩
  · rw [← e]; exact ⟨(h.nf hp).1, (h.nf hp).2, h.zc.2 p hp⟩

/-- `Θ` を延ばすか `v` を大きくすると、`cz` は小さくならない -/
theorem cz_mono (hv : v ≤ w) : ∀ {l}, Tg m (l ++ Θ) → cz m Θ v ≤ cz m (l ++ Θ) w
  | [], h => by
    induction Θ with
    | nil => exact .inr rfl
    | cons a Θ ih =>
      rw [List.nil_append, Of.cz, Of.cz]
      split
      · rw [ite_eq_left (le_le ‹_› hv)]; exact .inr rfl
      · split
        · exact (cz_mem (m := m) (Θ := Θ) (v := v)).elim (fun e => e ▸ Z_le _) fun ⟨p, hp, e, _⟩ => e ▸ h.2.1 p hp
        · exact ih h.2.2
  | a :: l, h => by
    rw [List.cons_append, Of.cz]
    split
    · have h1 := cz_mono hv h.2.2
      exact (cz_mem (m := m) (Θ := Θ) (v := v)).elim (fun e => e ▸ Z_le _) fun ⟨p, hp, e, _⟩ =>
        e ▸ h.2.1 p (List.mem_append_right _ hp)
    · exact cz_mono hv h.2.2

theorem clo_lt (h : Tg m Θ) (h' : v < w) (hw : isNF w) : clo m Θ v < clo m Θ w :=
  lt_le (sadd_lt h') (sadd_le_l (cz_mono (l := []) (.inl h') h) h.cz.1 h.cz.1 hw)

theorem clo_low (h : v < P m Z Z) : clo m Θ v = v := by
  have : cz m Θ v = Z := (cz_mem (m := m) (Θ := Θ) (v := v)).resolve_right fun ⟨p, _, _, h'⟩ =>
    absurd_le (lt_le h (ge_P .refl)) h'
  rw [clo, this]; rfl

theorem Gd.clo (hg : Gd b s (m + 1) g) (h : Tg m Θ) : Gd b s (m + 1) fun u => clo m Θ (g u) where
  z := by rw [hg.z]; exact clo_low (show Z < P m Z Z from trivial)
  nf hu hl := ⟨sadd_nf h.cz.1 (hg.nf hu hl).1, sadd_idx h.cz.2.1 (hg.nf hu hl).2⟩
  lt hu hv hl hlt := by
    exact clo_lt h (hg.lt hu hv hl hlt) (hg.nf hv hl).1

theorem F_idx (hρ : ∀ {u}, Ok b s u → lev u ≤ n → ρ u < P n Z Z) (hn : n ≤ k) : ∀ {x}, Ok b s x → lev x ≤ k →
    F b n ρ x < P k Z Z := by
  intro x hx hl
  by_cases h : lev x ≤ n
  · rw [F_leaf h]; exact lt_le (hρ hx h) (ge_P hn)
  have h := Nat.lt_of_not_le h
  by_cases hp : MahloOCF.isPrincipal x = true
  · rw [F_node (m := lev x - 1) hx.w (by omega) (by omega) hp]; exact .inl (by omega)
  · cases x with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | plus y z =>
      have h : n < lev y := h
      have hl : lev y ≤ k := hl
      rw [F_plus hx.w h, F_node (m := lev y - 1) hx.w.plus.1 (by omega) (by omega) hx.w.plus.2.2.1]
      exact .inl (by omega)
    | _ => exact (hp rfl).elim

theorem F_ge {x : Tm} (hx : WNF x) (h : k < lev x) (hn : n ≤ k) : P k Z Z ≤ F b n ρ x := by
  by_cases hp : MahloOCF.isPrincipal x = true
  · rw [F_node (m := lev x - 1) hx (by omega) (by omega) hp]; exact ge_P (by omega)
  · cases x with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | plus y z =>
      have h : k < lev y := h
      rw [F_plus hx (Nat.lt_of_le_of_lt hn h), F_node (m := lev y - 1) hx.plus.1 (by omega) (by omega) hx.plus.2.2.1]
      exact ge_P (by omega)
    | _ => exact (hp rfl).elim

/-- 段 `n` から始めた写像が、大きさ `s` 以下の標準形の上で、標準形への狭義単調な写像であること -/
def Mn (b s : Nat) : Prop := ∀ {n ρ}, Gd b s n ρ → (∀ {x}, Ok b s x → isNF (F b n ρ x)) ∧
  ∀ {x y}, Ok b s x → Ok b s y → Lt x y → F b n ρ x < F b n ρ y

theorem Mn.gd (h : Mn b s) (hg : Gd b s n ρ) (hn : n ≤ k) : Gd b s k (F b n ρ) where
  z := by rw [F_leaf (Nat.zero_le _), hg.z]
  nf hu hl := ⟨(h hg).1 hu, F_idx (fun hu hl => (hg.nf hu hl).2) hn hu hl⟩
  lt hu hv _ := (h hg).2 hu hv

/-! ## 節の中身の上限と、葉についての条件 -/

/-- 添字が `m` より大きい節の中身はどれも `S` 未満で、添字が `m` の成分はどれも `Φ` を満たすこと -/
def Wd (m : Nat) (S : T) (Φ : T → Prop) : T → Prop
  | Z => True
  | P i q r => (m < i → q < S ∧ Wd m S Φ q ∧ Wd m S Φ r) ∧ (i = m → Φ (P i q r))

variable {Φ Ψ : T → Prop}

theorem Wd.low (h : x < P m Z Z) : Wd m S Φ x := by
  cases x with
  | Z => trivial
  | P => exact ⟨(nn · (Nat.le_of_lt (idx_lt h))), (nq (idx_lt h) ·.symm)⟩

theorem Wd.leaf (h : x < P (m + 1) Z Z) (hx : Φ x) : Wd m S Φ x := by
  cases x with
  | Z => trivial
  | P => exact ⟨(nn · (Nat.le_of_lt_succ (idx_lt h))), fun _ => hx⟩

theorem Wd.mono (hS : S ≤ S') (h : ∀ x, Φ x → Ψ x) : ∀ {x}, Wd m S Φ x → Wd m S' Ψ x
  | Z, _ => trivial
  | P _ _ _, k => ⟨fun i => ⟨lt_le (k.1 i).1 hS, mono hS h (k.1 i).2.1, mono hS h (k.1 i).2.2⟩, fun e => h _ (k.2 e)⟩

theorem Wd.ap (hx : m < i) (h : Wd m S Φ (P i q r)) (hy : ∀ {r}, Wd m S Φ r → Wd m S Φ (Of.ap r y)) :
    Wd m S Φ (Of.ap (P i q r) y) := ⟨fun k => ⟨(h.1 k).1, (h.1 k).2.1, hy (h.1 k).2.2⟩, (nq hx ·)⟩

theorem uu_lt (h : m < b) : uu b (m + 1) + 4 = uu b m := by simp only [uu]; omega
theorem uu_ge : b ≤ uu b m := Nat.le_add_left _ _

/-- 列の値を、項目ごとの条件から調べる -/
theorem ky_wd {K : T → List (T × T) → Prop} {Q : T → Prop} (hQ : Q Z) (hc : ∀ {i q r}, Q (P i q Z) → Q r → Q (P i q r))
    (h : ∀ {θ Θ e}, e ∈ σ → K θ Θ → Q (P (uu b m + 3) (it b m E g Θ e) Z) ∧
      K (ap θ (P (uu b m + 3) (it b m E g Θ e) Z)) (nx b m E g θ Θ e)) (hK : K θ Θ) : Q (ky b m E g θ Θ σ) := by
  induction σ generalizing θ Θ with
  | nil => exact hQ
  | cons e s ih =>
    have h1 := h List.mem_cons_self hK
    exact hc h1.1 (ih (fun he => h (List.mem_cons_of_mem _ he)) h1.2)

/-- 和の成分の添字がどれも `m` より大きいこと -/
def Sp (m : Nat) : T → Prop
  | Z => True
  | P i _ r => m < i ∧ Sp m r

theorem Sp.sadd (hx : Sp m x) (hy : Sp m y) : Sp m (sadd x y) := by
  induction x with
  | Z => exact hy
  | P i q r _ ih => rw [Of.sadd]; split <;> first | exact hy | exact ⟨hx.1, ih hx.2⟩

theorem Wd.sadd (hm : Sp m x) (hx : Wd m S Φ x) (hy : Wd m S Φ y) : Wd m S Φ (sadd x y) := by
  induction x with
  | Z => exact hy
  | P i q r _ ih =>
    rw [Of.sadd]; split
    · exact hy
    · exact ⟨fun k => ⟨(hx.1 k).1, (hx.1 k).2.1, ih hm.2 (hx.1 k).2.2⟩, (nq hm.1 ·)⟩

/-- 葉の値が満たす条件は、写像の値の葉でも成り立つ -/
theorem F_wd {N : Nat} {P : Tm → Prop} (hm : m < N) (hN : N ≤ b) (hS : T.P (uu b N + 5) Z Z ≤ S)
    (hρ : ∀ {u}, Ok b s u → lev u ≤ N → ρ u < T.P N Z Z) (hC : Cl P)
    (hP : ∀ {u}, P u → Ok b s u → lev u ≤ N → Wd m S Φ (ρ u)) {x : Tm} (hx : Ok b s x) (h : Al N P x) :
    Wd m S Φ (F b N ρ x) := by
  generalize hr : x.size = r
  induction r using Nat.strongRecOn generalizing N ρ P x with
  | _ r ih =>
  subst hr
  by_cases hl : lev x ≤ N
  · rw [F_leaf hl]; exact hP ((Al.self hl).1 h) hx hl
  have hl := Nat.lt_of_not_le hl
  have hi {k q r} (h : k ≤ uu b N + 4) : T.P k q r < S :=
    lt_le (t := T.P (uu b N + 5) Z Z) (.inl (Nat.lt_succ_of_le h)) hS
  -- 階が `m' + 1` の和でない項
  have node {x : Tm} (hx : Ok b s x) (h : Al N P x) (hp : MahloOCF.isPrincipal x = true) (hl : N < lev x)
      (ih : ∀ {N : Nat} {ρ : Tm → T} {P : Tm → Prop}, m < N → N ≤ b → T.P (uu b N + 5) Z Z ≤ S →
        (∀ {u}, Ok b s u → lev u ≤ N → ρ u < T.P N Z Z) → Cl P → (∀ {u}, P u → Ok b s u → lev u ≤ N → Wd m S Φ (ρ u)) →
        ∀ {y : Tm}, y.size < x.size → Ok b s y → Al N P y → Wd m S Φ (F b N ρ y)) :
      ∃ m' k, F b N ρ x = T.P m' k Z ∧ m < m' ∧ k < S ∧ Wd m S Φ k := by
    obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = lev x := ⟨lev x - 1, by omega⟩
    have hNm : N ≤ m' := by omega
    have hb : m' + 1 ≤ b := hm' ▸ Nat.le_trans MahloOCF.lev_hb hx.b
    have hu : uu b m' ≤ uu b N := by simp only [uu]; omega
    have hbu : b ≤ uu b m' := uu_ge
    have hmm : m < m' := Nat.lt_of_lt_of_le hm hNm
    refine ⟨m', _, F_node hx.w hm' hNm hp, hmm, ?_⟩
    obtain ⟨k, rfl⟩ | hnb := (MahloOCF.nb_or_M hp).symm
    · rw [kF, MahloOCF.stk_M]; exact ⟨Z_lt hS, trivial⟩
    obtain ⟨r, hr⟩ : ∃ r, x.size = r + 1 := ⟨x.size - 1, by have := MahloOCF.Tm.size_pos x; omega⟩
    have hrs := hr ▸ hx.s
    have hO : Ok b (r + 1) x := ⟨hx.w, hx.b, Nat.le_of_eq hr⟩
    have hidx {u} (hu : Ok b s u) (h : lev u ≤ m' + 1) : F b N ρ u < T.P (m' + 1) Z Z :=
      F_idx hρ (Nat.le_succ_of_le hNm) hu h
    have hF {u} (hu : Ok b r u) (h : Al N P u) : Wd m S Φ (F b N ρ u) :=
      ih hm hN hS hρ hC hP (by have := hu.s; omega) (hu.mono (by omega)) h
    -- 一段上の階から始めた値
    have hD {ρ' : Tm → T} (h1 : ∀ {u}, Ok b s u → lev u ≤ m' + 1 → ρ' u < T.P (m' + 1) Z Z)
        (h2 : ∀ {u}, Ok b r u → Al N P u → Wd m S Φ (ρ' u)) {d} (hd : Ok b r d) (h : Al N P d) :
        Wd m S Φ (F b (m' + 1) ρ' d) ∧ F b (m' + 1) ρ' d < T.P b Z Z := by
      refine ⟨?_, F_idx h1 hb (hd.mono (by omega)) (Nat.le_trans MahloOCF.lev_hb hd.b)⟩
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := MahloOCF.Tm.size_pos d; have := hd.s; omega⟩
      refine ih (P := fun u => WNF u ∧ u.size ≤ r + 1 ∧ Al N P u) (Nat.lt_succ_of_lt hmm) hb
        (le_le (ge_P (by simp only [uu]; omega)) hS) h1 (cl_up hC) (fun h3 h4 _ => h2 ⟨h3.1, h4.b, h3.2.1⟩ h3.2.2)
        (by have := hd.s; omega) (hd.mono (by omega)) (al_wnf hd.w hd.s (by omega) h)
    have key := ky_wd (b := b) (m := m') (E := F b) (g := F b N ρ) (σ := stk x) (θ := Z) (Θ := [])
      (K := fun _ Θ => ∀ p, p ∈ Θ → Sp m p.2 ∧ Wd m S Φ p.2 ∧ p.2 < T.P (m' + 1) Z Z)
      (Q := fun k => k < T.P (uu b m' + 4) Z Z ∧ Wd m S Φ k ∧ Sp m k) ⟨trivial, trivial, trivial⟩
      (fun h1 h2 => ⟨.inl (idx_lt h1.1), ⟨fun k => ⟨(h1.2.1.1 k).1, (h1.2.1.1 k).2.1, h2.2.1⟩, (nq h1.2.2.1 ·)⟩,
        h1.2.2.1, h2.2.2⟩)
      (fun {θ Θ e} he hK => ?_) nofun
    · exact ⟨lt_le key.1 (le_le (ge_P (by omega)) hS), key.2.1⟩
    have ⟨ht, ⟨h1, h2⟩, h3⟩ := ents hC hO hl h he
    have hz {v} : Sp m (cz m' Θ v) ∧ Wd m S Φ (cz m' Θ v) ∧ cz m' Θ v < T.P (m' + 1) Z Z :=
      cz_mem.elim (fun e => by rw [e]; exact ⟨trivial, trivial, trivial⟩) fun ⟨p, hp, e, _⟩ => e ▸ hK p hp
    have hzc : Sp m (zc Θ) ∧ Wd m S Φ (zc Θ) ∧ zc Θ < T.P (m' + 1) Z Z := by
      cases Θ with
      | nil => exact ⟨trivial, trivial, trivial⟩
      | cons p Θ => exact hK p List.mem_cons_self
    have hD1 := hD (ρ' := fun u => clo m' Θ (F b N ρ u)) (fun hu hl => sadd_idx hz.2.2 (hidx hu hl))
      (fun hu ha => hz.2.1.sadd hz.1 (hF hu ha)) h1 h2
    have hk : uu b m' + 1 + e.t ≤ uu b m' + 3 := by omega
    have hL {L : T} (hL : Wd m S Φ L) : T.P (uu b m' + 3) (xd b m' (F b) (F b N ρ) Θ e L) Z < T.P (uu b m' + 4) Z Z ∧
        Wd m S Φ (T.P (uu b m' + 3) (xd b m' (F b) (F b N ρ) Θ e L) Z) ∧ Sp m (T.P (uu b m' + 3) (xd b m' (F b) (F b N ρ) Θ e L) Z) :=
      ⟨.inl (Nat.lt_succ_self _), ⟨fun _ => ⟨hi (by omega), ⟨fun _ => ⟨lt_le hD1.2 (le_le (ge_P (by omega)) hS), hD1.1, hL⟩,
        (nq (by omega) ·)⟩, trivial⟩, (nq (by omega) ·)⟩, (by omega), trivial⟩
    unfold it nx
    split <;> rename_i a ho
    · exact ⟨hL ⟨fun _ => ⟨Z_lt hS, trivial, trivial⟩, (nq (by omega) ·)⟩, hK⟩
    · have h4 := h3 a ho
      have hD2 := hD (ρ' := F b N ρ) hidx hF h4.1 h4.2
      have hh' : Wd m S Φ (hh b m' (F b) (F b N ρ) a) := ⟨fun _ => ⟨hi (by omega),
        ⟨fun _ => ⟨lt_le hD2.2 (le_le (ge_P (by omega)) hS), hD2.1, trivial⟩, (nq (by omega) ·)⟩, trivial⟩, (nq hmm ·)⟩
      have hw : Wd m S Φ (wl b m' (F b) (F b N ρ) Θ a) := hzc.2.1.sadd hzc.1 hh'
      exact ⟨hL hw, fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ ⟨hzc.1.sadd ⟨hmm, trivial⟩, hw,
        sadd_idx hzc.2.2 (.inl (Nat.lt_succ_self _))⟩) (hK p)⟩
  by_cases hp : MahloOCF.isPrincipal x = true
  · obtain ⟨m', k, e, h1, h2, h3⟩ := node hx h hp hl fun a b c d e f y hy ho ha =>
      ih _ hy a b c d e f ho ha rfl
    rw [e]; exact ⟨fun _ => ⟨h2, h3, trivial⟩, (nq h1 ·)⟩
  · cases x with
    | zero => exact absurd hl (Nat.not_lt_zero _)
    | plus y z =>
      have hl : N < lev y := hl
      have h4 := h.2 hl
      have h5 := hx.w.plus
      have h6 := hx.b
      have h7 := hx.s
      simp only [MahloOCF.hb, MahloOCF.Tm.size] at h6 h7
      obtain ⟨m', k, e, h1, h2, h3⟩ := node (x := y) ⟨h5.1, by omega, by omega⟩ h4.1 h5.2.2.1 hl
        fun a b c d e f z hz ho ha => ih z.size (by simp only [MahloOCF.Tm.size]; omega) a b c d e f ho ha rfl
      rw [F_plus hx.w hl, e]
      exact ⟨fun _ => ⟨h2, h3, ih z.size (by simp only [MahloOCF.Tm.size]; omega) hm hN hS hρ hC hP
        ⟨h5.2.1, by omega, by omega⟩ h4.2 rfl⟩, (nq h1 ·)⟩
    | _ => exact (hp rfl).elim

/-! ## 標準形の条件への翻訳 -/

variable {β φ : T → Prop} {V : T → T → Prop} {cc : T → Prop} {X : T → T}

theorem H_of_Wd (hl : m < l) (hS : S ≤ θ) : ∀ {x φ}, Wd m S Φ x → H l β (· < P l θ Z) φ x
  | Z, _, _ => trivial
  | P _ _ _, _, h => ⟨fun k => have h := h.1 (Nat.lt_trans hl k); ⟨H_of_Wd hl hS h.2.1, H_of_Wd hl hS h.2.2⟩,
      fun e _ => have h := h.1 (e ▸ hl); ⟨e ▸ lt_P1 (lt_le h.1 hS), H_of_Wd hl hS h.2.1, H_of_Wd hl hS h.2.2⟩⟩

theorem G_of_Wd (hΦ : ∀ w, Φ w → cc w ∧ I m β (V w) w) : ∀ {x φ}, Wd m S Φ x → G m β cc V φ x
  | Z, _, _ => trivial
  | P _ _ _, _, h => ⟨fun k => have h := h.1 k; ⟨G_of_Wd hΦ h.2.1, G_of_Wd hΦ h.2.2⟩, fun e _ => by
      have ⟨h1, h2⟩ := hΦ _ (h.2 e)
      exact ⟨h1, (h2.2 e trivial).2⟩⟩

/-- 葉 `w` の各項の引数の中の条件 -/
def Ct (m : Nat) (β : T → Prop) (S : T) : T → Prop
  | Z => True
  | P i q r => (i = m → G m β (· < S) (fun _ => (· < S)) β q) ∧ Ct m β S r

theorem Ct.toH : ∀ {w φ}, isNF w → w < S → w < M m → Ct m β S w → H m β (· < S) φ w
  | Z, _, _, _, _, _ => trivial
  | P _ _ _, _, hw, h1, h2, h => ⟨(nn · (P_M.1 h2)), fun e _ => ⟨h1, h.1 e,
      Ct.toH hw.2.1 (trans hw.2.2.1 h1) (trans hw.2.2.1 h2) h.2⟩⟩

theorem Ct.toI (hw : isNF w) (h1 : w ≤ S) (h2 : w < M m) (h : Ct m β S w) : I m β (· < S) w := by
  cases w with
  | Z => trivial
  | P => exact ⟨(nn · (P_M.1 h2)), fun e _ => ⟨trivial, h.1 e, Ct.toH hw.2.1 (lt_le hw.2.2.1 h1) (trans hw.2.2.1 h2) h.2⟩⟩

theorem Ct.low (h : isNF w) (h' : w < P m Z Z) : Ct m β S w := by
  induction w with
  | Z => trivial
  | P i q r _ ih => exact ⟨(nq (idx_lt h') ·.symm), ih h.2.1 (trans h.2.2.1 h')⟩

theorem Ct.of_H : ∀ {w cc}, isNF w → w < M m → G m β cc (fun _ => (· < S)) Tt w → Ct m β S w
  | Z, _, _, _, _ => trivial
  | P _ _ _, _, hw, h2, h => by
    obtain h3 | h3 := Nat.lt_or_eq_of_le (P_M.1 h2)
    · exact Ct.low hw (.inl h3)
    · have h := h.2 h3 trivial
      exact ⟨fun _ => h.2.1, of_H hw.2.1 (trans hw.2.2.1 h2) h.2.2⟩

theorem Ct.sadd (hx : Ct m β S x) (hy : Ct m β S y) : Ct m β S (sadd x y) := by
  induction x with
  | Z => exact hy
  | P i q r _ ih => rw [Of.sadd]; split <;> first | exact hy | exact ⟨hx.1, ih hx.2⟩

theorem Ct.ap (hx : Ct m β S x) (hy : Ct m β S y) : Ct m β S (ap x y) := by
  induction x with
  | Z => exact hy
  | P i q r _ ih => exact ⟨hx.1, ih hx.2⟩

theorem Ct.mono {β' : T → Prop} (hβ : ∀ t, β' t → β t) (hS : S ≤ S') : ∀ {w}, Ct m β S w → Ct m β' S' w
  | Z, _ => trivial
  | P _ _ _, h => ⟨fun e => G_mono hβ (fun _ h _ => lt_le h hS) (fun _ _ h _ => lt_le h hS) (fun _ _ => hβ _) (h.1 e),
      mono hβ hS h.2⟩

/-- 葉の各項の引数が `S` 未満 -/
def Kb (m : Nat) (S : T) : T → Prop
  | Z => True
  | P i q r => (i = m → q < S) ∧ Kb m S r

theorem no_pos (hm : m + 1 < j) (hβ : ∀ t, β t → P j Z Z ≤ t) (h : x < P j Z Z) : G m β cc V β x := G_iff.2 fun C κ hF _ hp => by
  refine absurd_le ?_ (hβ _ hp)
  cases hF with
  | nil => exact .inl hm
  | c1 | c2 => exact .inl (idx_lt h)

theorem Kb.ct (hm : m + 1 < j) (hβ : ∀ t, β t → P j Z Z ≤ t) : ∀ {w}, Kb m (P j Z Z) w → Ct m β S w
  | Z, _ => trivial
  | P _ _ _, h => ⟨fun e => no_pos hm hβ (h.1 e), ct hm hβ h.2⟩

theorem it_xd : ∃ y, it b m E g Θ e = xd b m E g Θ e y := by unfold it; split <;> exact ⟨_, rfl⟩

/-- 段 `m` の葉の値 `g` の条件。`g` は階が `m + 1` 以下の項の値 -/
structure Lv (b s m : Nat) (g : Tm → T) : Prop where
  h : Mn b s
  hm : m + 1 ≤ b
  gd : Gd b s (m + 1) g
  k : ∀ {u}, Ok b s u → lev u ≤ m + 1 → Kb m (P (uu b m + 4) Z Z) (g u)
  low : ∀ {u}, Ok b s u → lev u ≤ m → g u < P m Z Z
  nd : ∀ {u}, Ok b s u → lev u = m + 1 → g u = P m (kF b m g Z [] (stk (MahloOCF.hd u))) (g (tl u))

section
variable (L : Lv b s m g) {a : Tm}
include L

/-- `Ψ` の引数の値 -/
theorem Lv.arg (ha : Ok b s a) : isNF (F b (m + 1) g a) ∧ F b (m + 1) g a < P b Z Z :=
  ⟨(L.h L.gd).1 ha, F_idx (fun hu hl => (L.gd.nf hu hl).2) L.hm ha (Nat.le_trans MahloOCF.lev_hb ha.b)⟩

theorem Lv.uu : Of.uu b (m + 1) + 5 = Of.uu b m + 1 := congrArg (· + 1) (uu_lt L.hm)

theorem Lv.wd {P : Tm → Prop} (hC : Cl P) (hρ : ∀ {u}, Ok b s u → lev u ≤ m + 1 → ρ u < T.P (m + 1) Z Z)
    (hP : ∀ {u}, P u → Ok b s u → lev u ≤ m + 1 → Wd m (T.P (Of.uu b m + 1) Z Z) Φ (ρ u))
    (ha : Ok b s a) (h : Al (m + 1) P a) : Wd m (T.P (Of.uu b m + 1) Z Z) Φ (F b (m + 1) ρ a) :=
  F_wd (Nat.lt_succ_self _) L.hm (.inr (by rw [L.uu])) hρ hC hP ha h

theorem Lv.hh_nf (ha : Ok b s a) : isNF (hh b m (F b) g a) := by
  have ⟨h1, h2⟩ := L.arg ha
  have hb : b ≤ Of.uu b m := uu_ge
  have hm := L.hm
  have h3 : F b (m + 1) g a < P (Of.uu b m + 4) Z Z := lt_le h2 (ge_P (by omega))
  have h4 : Wd m (P (Of.uu b m + 1) Z Z) (fun w => I m (P (Of.uu b m + 4) Z Z ≤ ·) (· < w) w)
      (F b (m + 1) g a) :=
    L.wd (P := fun _ => True) ⟨trivial, fun _ _ _ => trivial⟩ (fun hu hl => (L.gd.nf hu hl).2) (fun _ hu hl =>
      .leaf (L.gd.nf hu hl).2 (Ct.toI (L.gd.nf hu hl).1 (.inr rfl) (L.gd.nf hu hl).2
        (Kb.ct (by omega) (fun _ => id) (L.k hu hl)))) ha al_true
  have h5 := h4.mono (S' := P (Of.uu b m + 4) (F b (m + 1) g a) Z) (le_le (ge_P (by omega)) (le_P1 (Z_le _)))
    fun _ h => h
  have h6 : Wd m (P (Of.uu b m + 4) (F b (m + 1) g a) Z) _ (P (Of.uu b m + 4) (F b (m + 1) g a) Z) :=
    ⟨fun _ => ⟨lt_le h3 (le_P1 (Z_le _)), h5, trivial⟩, (nq (by omega) ·)⟩
  exact ⟨⟨h1, trivial, trivial, fun _ hl => triv (lt_le h3 (ge_P (Nat.le_of_lt hl))), triv h3⟩, trivial, trivial,
    fun _ hl => H_of_Wd hl (.inr rfl) h6,
    mono_β (fun _ h => .inl (le_lt (le_P1 (Z_le _)) h)) (G_of_Wd (fun _ h => ⟨trivial, h⟩) h6)⟩

theorem Lv.wl_nf (hT : Tg m Θ) (ha : Ok b s a) : isNF (wl b m (F b) g Θ a) ∧ wl b m (F b) g Θ a < P (m + 1) Z Z :=
  ⟨sadd_nf hT.zc.1.1 (L.hh_nf ha), sadd_idx hT.zc.1.2 (.inl (Nat.lt_succ_self _))⟩

theorem Lv.tg (hT : Tg m Θ) (he : eO b s e) : Tg m (nx b m (F b) g θ Θ e) := by
  unfold nx
  split
  · exact hT
  · exact ⟨L.wl_nf hT (he.2 _ ‹_›), fun p hp => le_le (hT.zc.2 p hp) le_sadd_l, hT⟩

/-- 引数が大きければ `Ψ` の引数の葉も大きい -/
theorem Lv.hh_lt {a' : Tm} (ha : Ok b s a) (ha' : Ok b s a') (h : Lt a a') : hh b m (F b) g a < hh b m (F b) g a' :=
  lt_P1 (lt_P1 ((L.h L.gd).2 ha ha' h))

theorem Lv.xd_lt (hT : Tg m Θ) (he : eO b s e) (hf : eO b s f) (h : dl e f) :
    xd b m (F b) g Θ e x < xd b m (F b) g Θ f y := by
  obtain h | ⟨h, h'⟩ := h
  · exact .inl (Nat.add_lt_add_left h _)
  · simp only [xd, h]; exact .inr ⟨rfl, .inl ((L.h (L.gd.clo hT)).2 he.1 hf.1 h')⟩

/-- 項目の大小 -/
theorem Lv.it_lt (hT : Tg m Θ) (he : eO b s e) (hf : eO b s f) (h : eLt e f) :
    it b m (F b) g Θ e < it b m (F b) g Θ f := by
  obtain h | ⟨h, h', h''⟩ := h
  · obtain ⟨_, h1⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := Θ) (e := e)
    obtain ⟨_, h2⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := Θ) (e := f)
    rw [h1, h2]; exact L.xd_lt hT he hf h
  · have h1 : xd b m (F b) g Θ e = xd b m (F b) g Θ f := by simp only [xd, h, h']
    unfold it
    rw [h1]
    split <;> rename_i a ho <;> rw [ho] at h''
    · exact h''.elim
    · split <;> rename_i a' ho' <;> rw [ho'] at h''
      · exact lt_P2 (L.wl_nf hT (he.2 _ ho)).2
      · exact lt_P2 (sadd_lt (L.hh_lt (he.2 _ ho) (hf.2 _ ho') h''))

/-- 列の大小 -/
theorem Lv.ky_lt : ∀ {σ τ θ Θ}, Tg m Θ → (∀ e, e ∈ σ → eO b s e) → (∀ e, e ∈ τ → eO b s e) → LLt σ τ →
    kF b m g θ Θ σ < kF b m g θ Θ τ
  | _, [], _, _, _, _, _, h => (MahloOCF.LLt_nil h).elim
  | [], _ :: _, _, _, _, _, _, _ => trivial
  | e :: σ, f :: τ, θ, Θ, hT, h1, h2, h => by
    have he := h1 _ List.mem_cons_self
    obtain h | ⟨rfl, h⟩ := h
    · exact .inr ⟨rfl, .inl (L.it_lt hT he (h2 _ List.mem_cons_self) h)⟩
    · exact lt_P2 (ky_lt (L.tg hT he) (fun e h => h1 e (List.mem_cons_of_mem _ h))
        (fun e h => h2 e (List.mem_cons_of_mem _ h)) h)

end

/-! ## 狭義単調なこと -/

theorem tl_spec {x : Tm} (hx : Ok b s x) (h0 : x ≠ .zero) :
    (Ok b s (MahloOCF.hd x) ∧ MahloOCF.isPrincipal (MahloOCF.hd x) = true) ∧
      (tl x = .zero ∨ Ok b (s - 1) (tl x) ∧ (tl x).size < x.size) ∧
      MahloOCF.summands x = MahloOCF.hd x :: MahloOCF.summands (tl x) := by
  cases x with
  | zero => exact (h0 rfl).elim
  | plus y z =>
    have h1 := hx.s
    have h2 := hx.b
    have h3 := MahloOCF.Tm.size_pos y
    simp only [MahloOCF.hb, MahloOCF.Tm.size] at h1 h2
    have h5 := hx.w.plus
    exact ⟨⟨⟨h5.1, (by omega : hb y ≤ b), (by omega : y.size ≤ s)⟩, h5.2.2.1⟩,
      .inr ⟨⟨h5.2.1, (by omega : hb z ≤ b), (by omega : z.size ≤ s - 1)⟩,
      by simp only [tl, MahloOCF.Tm.size]; omega⟩, rfl⟩
  | _ => exact ⟨⟨hx, rfl⟩, .inl rfl, rfl⟩

theorem lt_hd_tl {x y : Tm} (hx : Ok b s x) (hy : Ok b s y) (h0 : x ≠ .zero) (h : Lt x y) :
    Lt (MahloOCF.hd x) (MahloOCF.hd y) ∨ MahloOCF.hd x = MahloOCF.hd y ∧ Lt (tl x) (tl y) := by
  have h1 := tl_spec hx h0
  have h2 := tl_spec hy fun e => MahloOCF.not_lt_zero x (e ▸ h)
  unfold Lt at h
  rw [MahloOCF.cmp_eq, h1.2.2, h2.2.2] at h
  refine (MahloOCF.cmpList_lt_cases h).imp (MahloOCF.lt_principal_iff h1.1.2 h2.1.2).2 fun h => ⟨?_, ?_⟩
  · exact MahloOCF.eqY h1.1.1.w h2.1.1.w (by rw [MahloOCF.cmp_principal h1.1.2 h2.1.2]; exact h.1)
  · unfold Lt; rw [MahloOCF.cmp_eq]; exact h.2

theorem F_hd {x : Tm} (h0 : ρ .zero = Z) (hx : WNF x) (h : m + 1 = lev x) (hn : n ≤ m) :
    F b n ρ x = P m (kF b m (F b n ρ) Z [] (stk (MahloOCF.hd x))) (F b n ρ (tl x)) := by
  by_cases hp : MahloOCF.isPrincipal x = true
  · have h1 : MahloOCF.hd x = x ∧ tl x = .zero := by cases x <;> first | exact ⟨rfl, rfl⟩ | cases hp
    rw [h1.1, h1.2, F_leaf (x := .zero) (Nat.zero_le _), h0, F_node hx h hn hp]
  · cases x with
    | zero => cases h
    | plus y z =>
      rw [F_plus hx (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le hn) h), F_node hx.plus.1 h hn hx.plus.2.2.1]; rfl
    | _ => exact (hp rfl).elim

theorem ky_idx : ky b m E g θ Θ σ < P (uu b m + 4) Z Z := by
  cases σ
  · trivial
  · exact .inl (Nat.lt_succ_self _)

theorem kb_low (hx : isNF x) (h : x < P m Z Z) : Kb m S x := by
  induction x with
  | Z => trivial
  | P i q r _ ih => exact ⟨(nq (idx_lt h) ·.symm), ih hx.2.1 (trans hx.2.2.1 h)⟩

theorem Mn.lv (h : Mn b s) (hg : Gd b s n ρ) (hn : n ≤ m) (hm : m + 1 ≤ b) : Lv b s m (F b n ρ) := by
  refine ⟨h, hm, h.gd hg (Nat.le_succ_of_le hn), fun {u} hu hl => ?_,
    fun hu hl => F_idx (fun hu hl => (hg.nf hu hl).2) hn hu hl, fun hu hl => F_hd hg.z hu.w hl.symm hn⟩
  generalize hr : u.size = r
  induction r using Nat.strongRecOn generalizing u with
  | _ r ih =>
  subst hr
  obtain hl | hl := Nat.lt_or_eq_of_le hl
  · exact kb_low ((h hg).1 hu) (F_idx (fun hu hl => (hg.nf hu hl).2) hn hu (Nat.le_of_lt_succ hl))
  · have h0 : u ≠ .zero := by rintro rfl; cases hl
    have h2 := tl_spec hu h0
    rw [F_hd hg.z hu.w hl.symm hn]
    refine ⟨fun _ => ky_idx, ?_⟩
    obtain h3 | ⟨h3, h4⟩ := h2.2.1
    · rw [h3, F_leaf (Nat.zero_le _), hg.z]; trivial
    · refine ih _ h4 (h3.mono (Nat.sub_le _ _)) ?_ rfl
      rw [← hl]
      cases u with
      | plus y z => exact MahloOCF.lev_plus (a := y) hu.w
      | _ => exact Nat.zero_le _

/-- 狭義単調なことの、大きさについての帰納の一段 -/
theorem Mn.lt_succ (h : Mn b s) (hg : Gd b (s + 1) n ρ) {x y : Tm} (hx : Ok b (s + 1) x) (hy : Ok b (s + 1) y)
    (hl : Lt x y) : F b n ρ x < F b n ρ y := by
  have hg' : Gd b s n ρ := ⟨hg.z, fun hu => hg.nf (hu.mono (Nat.le_succ _)), fun hu hv =>
    hg.lt (hu.mono (Nat.le_succ _)) (hv.mono (Nat.le_succ _))⟩
  have h1 := MahloOCF.lev_le_of_lt_gen hl
  by_cases hn : lev y ≤ n
  · rw [F_leaf hn, F_leaf (Nat.le_trans h1 hn)]; exact hg.lt hx hy hn hl
  have hn := Nat.lt_of_not_le hn
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = lev y := ⟨lev y - 1, by omega⟩
  have hm' : m + 1 ≤ b := hm ▸ Nat.le_trans MahloOCF.lev_hb hy.b
  obtain h1 | h1 := Nat.lt_or_eq_of_le h1
  · refine lt_le (F_idx (k := m) (fun hu hl => (hg.nf hu hl).2) (by omega) hx (by omega)) (F_ge hy.w (by omega) (by omega))
  have L := h.lv hg' (m := m) (by omega) hm'
  have hx0 : x ≠ .zero := by rintro rfl; rw [← h1] at hm; cases hm
  have hy0 : y ≠ .zero := by rintro rfl; cases hm
  have hx' := tl_spec hx hx0
  have hy' := tl_spec hy hy0
  rw [F_hd hg.z hx.w (hm.trans h1.symm) (by omega), F_hd hg.z hy.w hm (by omega)]
  obtain h2 | ⟨h2, h3⟩ := lt_hd_tl hx hy hx0 hl
  · refine lt_P1 (L.ky_lt trivial (fun _ => stk_eO hx'.1.1) (fun _ => stk_eO hy'.1.1) (MahloOCF.stk_lt hx'.1.1.w hy'.1.1.w
      hx'.1.2 hy'.1.2 ?_ h2))
    rw [MahloOCF.lev_hd, MahloOCF.lev_hd, h1]
  · have h4 := (hy'.2.1.resolve_left (MahloOCF.not_lt_om_zero h3)).1
    rw [h2]
    refine lt_P2 ((h hg').2 ?_ h4 h3)
    exact hx'.2.1.elim (fun e => e ▸ .zero (Nat.le_trans (MahloOCF.Tm.size_pos _) h4.s)) (·.1)

/-! ## 標準形になること -/

theorem st_fst : ∀ {c : List Ent} {θ Θ}, (st b m E g θ Θ c).1 = ap θ (ky b m E g θ Θ c)
  | [], _, _ => ap_Z.symm
  | e :: c, _, _ => by rw [st, st_fst, ky, ap_assoc]; rfl

theorem ky_app : ∀ {c : List Ent} {θ Θ}, ky b m E g θ Θ (c ++ σ) = ap (ky b m E g θ Θ c)
    (ky b m E g (st b m E g θ Θ c).1 (st b m E g θ Θ c).2 σ)
  | [], _, _ => rfl
  | e :: c, _, _ => by rw [List.cons_append, ky, ky, st, ky_app]; rfl

theorem st_app : ∀ {c : List Ent} {θ Θ}, st b m E g θ Θ (c ++ σ) = st b m E g (st b m E g θ Θ c).1 (st b m E g θ Θ c).2 σ
  | [], _, _ => rfl
  | e :: c, _, _ => by rw [List.cons_append, st, st, st_app]

section
variable (L : Lv b s m g) {a : Tm}
include L

theorem Lv.tgs : ∀ {c : List Ent} {θ Θ}, Tg m Θ → (∀ e, e ∈ c → eO b s e) → Tg m (st b m (F b) g θ Θ c).2
  | [], _, _, h, _ => h
  | _ :: c, _, _, h, hc => tgs (c := c) (L.tg h (hc _ List.mem_cons_self)) fun e he => hc e (List.mem_cons_of_mem _ he)

/-- 列 `σ` が `c ++ [e]` より前で、`e` と同じ `t`・`d` の項目を持たないとき、`σ` の値は、`e` の葉を `Z` にした値より小さい -/
theorem Lv.ky_lt' (he : eO b s e) : ∀ {c σ : List Ent} {θ Θ}, Tg m Θ → (∀ e, e ∈ c → eO b s e) → (∀ e, e ∈ σ → eO b s e) →
    LLt σ (c ++ [e]) → (∀ f, f ∈ σ → ¬ (f.t = e.t ∧ f.d = e.d)) →
    kF b m g θ Θ σ < ap (kF b m g θ Θ c) (P (Of.uu b m + 3) (xd b m (F b) g (st b m (F b) g θ Θ c).2 e Z) Z)
  | [], [], _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _, _ => trivial
  | [], f :: σ, _, _, hT, _, h2, h, ht => by
    obtain h | ⟨_, h⟩ := h
    · obtain h | ⟨h3, h4, _⟩ := h
      · obtain ⟨_, h1⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := ‹_›) (e := f)
        refine .inr ⟨rfl, .inl ?_⟩
        rw [h1]; exact L.xd_lt hT (h2 _ List.mem_cons_self) he h
      · exact (ht f List.mem_cons_self ⟨h3, h4⟩).elim
    · exact (MahloOCF.LLt_nil h).elim
  | e' :: c, f :: σ, _, _, hT, h1, h2, h, ht => by
    have h3 := h2 _ List.mem_cons_self
    obtain h | ⟨rfl, h⟩ := h
    · exact .inr ⟨rfl, .inl (L.it_lt hT h3 (h1 _ List.mem_cons_self) h)⟩
    · exact lt_P2 (ky_lt' he (L.tg hT h3) (fun e h => h1 e (List.mem_cons_of_mem _ h))
        (fun e h => h2 e (List.mem_cons_of_mem _ h)) h fun e h => ht e (List.mem_cons_of_mem _ h))

/-- 項目の値は標準形 -/
theorem Lv.it_nf (hT : Tg m Θ) (he : eO b s e) (ht : e.t ≤ 2) : isNF (P (Of.uu b m + 3) (it b m (F b) g Θ e) Z) := by
  have hm := L.hm
  have hb : b ≤ Of.uu b m := uu_ge
  have hg := L.gd.clo hT
  have h1 : isNF (F b (m + 1) (fun u => clo m Θ (g u)) e.d) := (L.h hg).1 he.1
  have h2 : F b (m + 1) (fun u => clo m Θ (g u)) e.d < P b Z Z :=
    F_idx (fun hu hl => (hg.nf hu hl).2) L.hm he.1 (Nat.le_trans MahloOCF.lev_hb he.1.b)
  have h : ∀ {y}, isNF y → y < P (b + 1) Z Z → isNF (P (Of.uu b m + 3) (xd b m (F b) g Θ e y) Z) := fun {y} h3 h4 => by
    have h5 : ∀ {k}, Of.uu b m + 1 + e.t ≤ k → F b (m + 1) (fun u => clo m Θ (g u)) e.d < P k Z Z ∧ y < P k Z Z :=
      fun hk => ⟨lt_le h2 (ge_P (by omega)), lt_le h4 (ge_P (by omega))⟩
    refine ⟨⟨h1, h3, lt_le (h5 .refl).2 (ge_P .refl), fun l hl => triv (h5 (Nat.le_of_lt hl)).1, triv (h5 .refl).1⟩, trivial,
      trivial, fun l hl => triv (.inl (by omega)), ?_⟩
    obtain h6 | h6 := Nat.lt_or_eq_of_le (by omega : Of.uu b m + 1 + e.t ≤ Of.uu b m + 3)
    · exact triv (.inl h6)
    · have h5 := h5 (Nat.le_of_eq h6)
      exact ⟨(nn · (Nat.le_of_eq h6)), fun _ _ => ⟨trivial, triv h5.1, triv h5.2⟩⟩
  unfold it; split
  · exact h ⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩ (.inl (by omega))
  · have h3 := L.wl_nf hT (he.2 _ ‹_›)
    exact h h3.1 (lt_le h3.2 (ge_P (by omega)))

omit L in
/-- 項目が標準形で、減っていくなら、列の値も標準形 -/
theorem ky_nf : ∀ {σ : List Ent} {θ Θ}, (∀ c e r, σ = c ++ e :: r →
      isNF (P (uu b m + 3) (it b m E g (st b m E g θ Θ c).2 e) Z) ∧ ∀ f r', r = f :: r' →
        it b m E g (st b m E g θ Θ (c ++ [e])).2 f < it b m E g (st b m E g θ Θ c).2 e) →
    isNF (ky b m E g θ Θ σ)
  | [], _, _, _ => trivial
  | e :: σ, θ, Θ, h => by
    have h1 := h [] e σ rfl
    refine ⟨h1.1.1, ky_nf fun c e' r h2 => h (e :: c) e' r (congrArg _ h2), ?_, h1.1.2.2.2⟩
    cases σ with
    | nil => trivial
    | cons f r => exact .inr ⟨rfl, .inl (h1.2 f r rfl)⟩

omit L in
/-- 列の前の部分は、`x` 以下の項の列 -/
theorem entry {x : Tm} (hx : Ok b s x) (hl : lev x = m + 1) {c r : List Ent} (h : stk x = c ++ e :: r) :
    ∃ y, (Ok b s y ∧ lev y = m + 1 ∧ MahloOCF.Le y x) ∧ nb y ∧ stk y = c ++ [e] ∧ e = en y :=
  MahloOCF.stk_pre (Q := fun y => Ok b s y ∧ lev y = m + 1 ∧ MahloOCF.Le y x) (fun _ ⟨h1, h2, h3⟩ nu h0 =>
    have h4 := (MahloOCF.par_spec h1.w nu).resolve_left h0
    ⟨h1.par nu, h4.2.2.1.trans h2, .inr (h3.elim (· ▸ h4.2.2.2) (MahloOCF.transY h4.1 h1.w hx.w h4.2.2.2))⟩)
    ⟨hx, hl, .inl rfl⟩ h

omit L in
theorem leafd {y : Tm} (hy : Ok b (s + 1) y) (hl : lev y = m + 1) (ny : nb y) :
    Al (m + 1) (fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧ Lt u y ∧ u.size ≤ (en y).d.size) (en y).d := by
  have h := (hy.node ny).1
  refine ((Al.of (n := m + 1) ⟨h.w, h.b, Nat.le_refl _⟩).and (hl ▸ Al.lt hy.w ny)).imp fun u hu =>
    ⟨⟨hu.1.1.mono h.s, hu.1.2⟩, hu.2, hu.1.1.s⟩

omit L in
theorem stk_ok {x : Tm} (hx : Ok b (s + 1) x) {c r : List Ent} (h : stk x = c ++ r) : (∀ e, e ∈ c → eO b s e) ∧
    ∀ e, e ∈ r → eO b s e := ⟨fun _ he => stk_eO hx (h ▸ List.mem_append_left _ he), fun _ he =>
      stk_eO hx (h ▸ List.mem_append_right _ he)⟩

omit L in
/-- `en y` の `d` の葉 `u` の列には、`en y` と同じ `t`・`d` の項目は無い -/
theorem no_tie {y u : Tm} (ny : nb y) (h2 : u.size ≤ (en y).d.size) (hf : f ∈ stk (MahloOCF.hd u)) :
    ¬ (f.t = (en y).t ∧ f.d = (en y).d) := by
  rintro ⟨h6, h7⟩
  have h9 := MahloOCF.size_hd (ζ := u)
  by_cases ht : f.t = 0
  · have h8 : (en y).d.size = 1 := by
      rw [h6] at ht
      cases y with
      | Psi π a => cases π <;> first | rfl | cases ht
      | Om | Xi => cases ht
      | _ => exact ny.elim
    have nu : nb (MahloOCF.hd u) := Decidable.byContradiction fun nu => by
      rw [MahloOCF.stk_not nu] at hf; cases hf
    have := MahloOCF.size_par nu
    have := MahloOCF.Tm.size_pos (par (MahloOCF.hd u))
    omega
  · have h8 := MahloOCF.ent_size hf ht
    rw [h7] at h8; omega

/-- 項目 `en y` の `d` の葉 `u` の値は、`y` の葉を `Z` にしたものより小さい -/
theorem Lv.below {y u : Tm} (hy : Ok b (s + 1) y) (hl : lev y = m + 1) (ny : nb y) {c : List Ent} (hc : stk y = c ++ [en y])
    (hu : Ok b s u ∧ lev u ≤ m + 1) (h1 : Lt u y) (h2 : u.size ≤ (en y).d.size) :
    g u < P m (ap (kF b m g Z [] c) (P (Of.uu b m + 3) (xd b m (F b) g (st b m (F b) g Z [] c).2 (en y) Z) Z)) Z := by
  obtain h3 | h3 := Nat.lt_or_eq_of_le hu.2
  · exact lt_le (L.low hu.1 (Nat.le_of_lt_succ h3)) (ge_P .refl)
  have h0 : u ≠ .zero := by rintro rfl; cases h3
  have hu' := tl_spec hu.1 h0
  rw [L.nd hu.1 h3]
  refine .inr ⟨rfl, .inl ?_⟩
  have h4 := stk_ok hy hc
  have h5 : Ok b (s + 1) (MahloOCF.hd u) := hu'.1.1.mono (Nat.le_succ _)
  refine L.ky_lt' (h4.2 _ List.mem_cons_self) trivial h4.1 (fun _ => stk_eO h5) ?_ fun f hf => no_tie ny h2 hf
  rw [← hc]
  exact MahloOCF.stk_lt h5.w hy.w hu'.1.2 ny.prin (by rw [MahloOCF.lev_hd, h3, hl]) ((MahloOCF.hd_lt hu.1.w ny.prin h0).2 h1)

/-- 項目の `d` の値は、その項目で `Θ` を延ばしても変わらない -/
theorem Lv.congr {y : Tm} (hy : Ok b (s + 1) y) (hl : lev y = m + 1) (ny : nb y) {c : List Ent} (hc : stk y = c ++ [en y]) :
    F b (m + 1) (fun u => clo m (nx b m (F b) g (kF b m g Z [] c) (st b m (F b) g Z [] c).2 (en y)) (g u)) (en y).d =
      F b (m + 1) (fun u => clo m (st b m (F b) g Z [] c).2 (g u)) (en y).d := by
  unfold nx
  split
  · rfl
  have hd := (hy.node ny).1
  have hs : 1 ≤ s := Nat.le_trans (MahloOCF.Tm.size_pos _) hd.s
  refine F_congr (P := fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧
    g u < P m (ap (kF b m g Z [] c) (P (Of.uu b m + 3) (xd b m (F b) g (st b m (F b) g Z [] c).2 (en y) Z) Z)) Z)
    ⟨⟨⟨.zero hs, Nat.zero_le _⟩, by rw [L.gd.z]; trivial⟩, fun u hu ⟨h1, h2⟩ => ?_⟩ (fun u hu => ?_) hd.w
    ((leafd hy hl ny).imp fun u hu => ⟨hu.1, L.below hy hl ny hc hu.1 hu.2.1 hu.2.2⟩)
  · have h3 := MahloOCF.lt_predT h1.1.w hu
    have h4 := h1.1.pred hu
    exact ⟨⟨h4, Nat.le_trans (MahloOCF.lev_le_of_lt_gen h3) h1.2⟩, trans (L.gd.lt h4 h1.1 h1.2 h3) h2⟩
  · rw [clo, cz, ite_eq_right fun h => absurd_le hu.2 h]

theorem Lv.key_nf {x : Tm} (hx : Ok b (s + 1) x) (hl : lev x = m + 1) : isNF (kF b m g Z [] (stk x)) := by
  refine ky_nf fun c e r h => ?_
  have h0 := stk_ok hx h
  have hT := L.tgs (θ := Z) (Θ := []) trivial h0.1
  have he := h0.2 _ List.mem_cons_self
  have h1 := (ents (P := fun _ => True) (n := 0) ⟨trivial, fun _ _ _ => trivial⟩ hx (by omega) al_true
    (h ▸ List.mem_append_right _ List.mem_cons_self : e ∈ stk x)).1
  refine ⟨L.it_nf hT he h1, fun f r' hr => ?_⟩
  subst hr
  obtain ⟨y, ⟨hy, hly, _⟩, ny, h2, rfl⟩ := entry hx hl h
  obtain ⟨z, ⟨hz, hlz, _⟩, nz, h3, rfl⟩ := entry (c := c ++ [en y]) (e := f) (r := r') hx hl (by rw [h]; simp)
  have hd : dl (en z) (en y) := by
    obtain ⟨c', h4, h5⟩ := MahloOCF.stk_snoc (Q := fun _ => True) (fun _ _ _ _ => trivial) (fun _ => trivial) nz
    rw [h3] at h4
    have h4 := (List.append_inj' h4 rfl).1
    obtain rfl | ⟨w, _, nw, h6, h7⟩ := h5
    · cases c <;> cases h4
    · obtain ⟨c'', h8, _⟩ := MahloOCF.stk_snoc (Q := fun _ => True) (fun _ _ _ _ => trivial) (fun _ => trivial) nw
      rw [h6, ← h4] at h8
      rw [(List.cons.inj (List.append_inj' h8 rfl).2).1]; exact h7
  have hT' := L.tg (θ := (st b m (F b) g Z [] c).1) hT he
  obtain ⟨w1, h4⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := (st b m (F b) g Z [] c).2) (e := en y)
  obtain ⟨w2, h5⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := (st b m (F b) g Z [] (c ++ [en y])).2) (e := en z)
  rw [h4, h5, st_app]
  refine lt_le (L.xd_lt (y := w1) hT' (stk_eO hz (h3 ▸ List.mem_append_right _ List.mem_cons_self)) he hd) (.inr ?_)
  have h6 := L.congr hy hly ny h2
  rw [show (st b m (F b) g Z [] c).1 = _ from st_fst]
  exact congrArg (P _ · w1) h6

/-- 添字が段 `m` より大きいところの条件 -/
theorem Lv.key_H {x : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) (hk : m < k) :
    H k β (· < P k (kF b m g Z [] (stk x)) Z) φ (kF b m g Z [] (stk x)) := by
  have hm := L.hm
  have hb : b ≤ Of.uu b m := uu_ge
  have h1 : Wd m (P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z) (fun _ => True)
      (kF b m g Z [] (stk x)) ∧ Sp m (kF b m g Z [] (stk x)) := by
    refine ky_wd (K := fun _ Θ => Tg m Θ) (Q := fun k => Wd m _ _ k ∧ Sp m k) ⟨trivial, trivial⟩
      (fun h1 h2 => ⟨⟨fun k => ⟨(h1.1.1 k).1, (h1.1.1 k).2.1, h2.1⟩, fun _ => trivial⟩, h1.2.1, h2.2⟩)
      (fun {θ Θ e} he hT => ⟨⟨⟨fun _ => ?_, fun _ => trivial⟩, by omega, trivial⟩, L.tg hT (stk_eO hx he)⟩) trivial
    have hg := L.gd.clo hT
    have h1 := (ents (P := fun _ => True) (n := 0) ⟨trivial, fun _ _ _ => trivial⟩ hx (by omega) al_true he).1
    have he := stk_eO hx he
    have h2 : F b (m + 1) (fun u => clo m Θ (g u)) e.d < P (Of.uu b m + 1) Z Z :=
      lt_le (F_idx (fun hu hl => (hg.nf hu hl).2) L.hm he.1 (Nat.le_trans MahloOCF.lev_hb he.1.b)) (ge_P (by omega))
    have h3 := (L.wd (P := fun _ => True) (Φ := fun _ => True) ⟨trivial, fun _ _ _ => trivial⟩ (fun hu hl => (hg.nf hu hl).2)
      (fun _ hu hl => .leaf (hg.nf hu hl).2 trivial) he.1 al_true).mono
      (S' := P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z) (.inl (P_lt (by omega))) fun _ => id
    have h4 : ∀ {y}, Wd m (P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z) (fun _ => True) y →
        xd b m (F b) g Θ e y < P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z ∧
          Wd m (P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z) (fun _ => True) (xd b m (F b) g Θ e y) ∧
          Wd m (P (Of.uu b m + 3) (P (Of.uu b m + 1) Z Z) Z) (fun _ => True) Z := fun hy =>
      ⟨(Nat.lt_or_eq_of_le (by omega : Of.uu b m + 1 + e.t ≤ Of.uu b m + 3)).elim .inl fun h =>
        .inr ⟨h, .inl h2⟩, ⟨fun _ => ⟨T.trans h2 (P_lt (by omega)), h3, hy⟩, fun _ => trivial⟩, trivial⟩
    unfold it; split
    · exact h4 ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun _ => trivial⟩
    · exact h4 (.leaf (L.wl_nf hT (he.2 _ ‹_›)).2 trivial)
  refine H_of_Wd hk ?_ h1.1
  cases h : stk x with
  | nil => rw [MahloOCF.stk_nb nx'] at h; cases h' : stk (par x) <;> rw [h'] at h <;> unfold MahloOCF.put at h <;>
      first | cases h | (split at h <;> cases h)
  | cons e r =>
    obtain ⟨y, h1⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := []) (e := e)
    rw [kF, ky, h1]
    exact le_P.2 (.inr ⟨rfl, ((ge_P (by omega) : _ ≤ xd b m (F b) g [] e y)).imp id fun h => ⟨h, Z_le _⟩⟩)

end

/-! ### 崩壊の引数の条件 -/

/-- `φ` で効く葉がどれも `S` 未満であること -/
def Bf (m : Nat) (S : T) : (T → Prop) → T → Prop
  | _, Z => True
  | φ, P i q r => (m < i → Bf m S (fun t => φ (P i t Z)) q ∧ Bf m S (fun t => φ (P i q t)) r) ∧ (i = m → φ (M m) → P i q r < S)

variable {φ' : T → Prop}

theorem Bf.mono (h : ∀ t, φ' t → φ t) : ∀ {x φ φ'}, (∀ t, φ' t → φ t) → Bf m S φ x → Bf m S φ' x
  | Z, _, _, _, _ => trivial
  | P _ _ _, _, _, h', k => ⟨fun i => ⟨mono h (fun _ => h' _) (k.1 i).1, mono h (fun _ => h' _) (k.1 i).2⟩,
      fun e i => k.2 e (h' _ i)⟩

theorem Bf.no : ∀ {x φ}, (∀ t, ¬ φ t) → Bf m S φ x
  | Z, _, _ => trivial
  | P _ _ _, _, h => ⟨fun _ => ⟨no fun _ => h _, no fun _ => h _⟩, fun _ k => (h _ k).elim⟩

theorem Bf.leaf (h : w < M m) (h' : φ (M m) → w < S) : Bf m S φ w := by
  cases w with
  | Z => trivial
  | P => exact ⟨(nn · (P_M.1 h)), fun _ => h'⟩

theorem Bf.of_Wd (h : ∀ w, Φ w → w < S) : ∀ {x φ}, Wd m S' Φ x → Bf m S φ x
  | Z, _, _ => trivial
  | P _ _ _, _, k => ⟨fun i => ⟨of_Wd h (k.1 i).2.1, of_Wd h (k.1 i).2.2⟩, fun e _ => h _ (k.2 e)⟩

/-- `x` 自身の条件と葉の上限から、しきい値 `β` についての条件が出る -/
theorem Bf.G {k : T} (hβ : ∀ t, β t → k < t) : ∀ {x φ φ'}, (∀ t, φ' t → φ t) →
    G m (k < ·) Tt (fun w => (· < w)) φ x → Bf m S φ' x → G m β (· < S) (fun _ => (· < S)) φ' x
  | Z, _, _, _, _, _ => trivial
  | P _ _ _, _, _, h, g, h' => ⟨fun i => ⟨G hβ (fun _ => h _) (g.1 i).1 (h'.1 i).1, G hβ (fun _ => h _) (g.1 i).2 (h'.1 i).2⟩,
      fun e i => by
        have h1 := h'.2 e i
        have h2 := g.2 e (h _ i)
        exact ⟨h1, G_mono hβ (fun _ h _ => trans h h1) (fun _ _ h _ => trans h h1) (fun _ _ => hβ _) h2.2.1,
          G_mono hβ (fun _ h _ => trans h h1) (fun _ _ h _ => trans h h1) (fun _ _ => id) h2.2.2⟩⟩

section
variable (L : Lv b s m g) {a : Tm}
include L

/-- 列 `σ` が `τ` より前のとき、`τ` の値より大きい位置にある `σ` の値の葉は、共通の部分の葉か、`τ` と同じ `d` の項目の葉 -/
theorem Lv.walk : ∀ {σ τ : List Ent} {θ Θ φ}, Tg m Θ → (∀ e, e ∈ σ → eO b s e) → (∀ e, e ∈ τ → eO b s e) → LLt σ τ →
    (∀ c f r r', σ = c ++ f :: r → τ = c ++ r' →
      ∀ φ, Bf m S φ (F b (m + 1) (fun u => clo m (st b m (F b) g θ Θ c).2 (g u)) f.d)) →
    (∀ c f r f' r' a a', σ = c ++ f :: r → τ = c ++ f' :: r' → f.t = f'.t → f.d = f'.d → f.o = some a → f'.o = some a' →
      a = a' ∨ Lt a a' → wl b m (F b) g (st b m (F b) g θ Θ c).2 a < S) →
    (∀ t, φ t → kF b m g θ Θ τ < t) → Bf m S φ (kF b m g θ Θ σ)
  | _, [], _, _, _, _, _, _, h, _, _, _ => (MahloOCF.LLt_nil h).elim
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _ => trivial
  | f :: σ, f' :: τ, θ, Θ, φ, hT, h1, h2, h, hA, hB, hφ => by
    have hf := h1 _ List.mem_cons_self
    have hf' := h2 _ List.mem_cons_self
    have hm := L.hm
    have hb : b ≤ Of.uu b m := uu_ge
    have hA0 := hA [] f σ (f' :: τ) rfl rfl
    have hB0 := fun a a' => hB [] f σ f' τ a a' rfl rfl
    have hr : Bf m S (fun t => φ (P (Of.uu b m + 3) (it b m (F b) g Θ f) t))
        (kF b m g (ap θ (P (Of.uu b m + 3) (it b m (F b) g Θ f) Z)) (nx b m (F b) g θ Θ f) σ) := by
      obtain h | ⟨rfl, h⟩ := h
      · exact .no fun t ht => absurd_le (hφ _ ht) (.inl (.inr ⟨rfl, .inl (L.it_lt hT hf hf' h)⟩))
      · refine walk (L.tg hT hf) (fun e h => h1 e (List.mem_cons_of_mem _ h)) (fun e h => h2 e (List.mem_cons_of_mem _ h)) h
          (fun c g' r r' e1 e2 => hA (f :: c) g' r r' (congrArg _ e1) (congrArg _ e2))
          (fun c g' r g'' r' a a' e1 e2 => hB (f :: c) g' r g'' r' a a' (congrArg _ e1) (congrArg _ e2)) fun t ht => ?_
        have := hφ _ ht
        simpa [kF, ky, lt_P, irrefl] using this
    refine ⟨fun _ => ⟨?_, hr⟩, (nq (by omega) ·)⟩
    have hx : ∀ {y}, (φ (P (Of.uu b m + 3) (xd b m (F b) g Θ f (M m)) Z) → y < M m → y < S) → (y = M m ∨ y < M m) →
        Bf m S (fun t => φ (P (Of.uu b m + 3) t Z)) (xd b m (F b) g Θ f y) := fun {y} h3 h4 => by
      refine ⟨fun _ => ⟨hA0 _, ?_⟩, (nq (by omega) ·)⟩
      obtain rfl | h4 := h4
      · exact ⟨fun _ => ⟨trivial, trivial⟩, (nq (Nat.lt_succ_self _) ·)⟩
      · exact .leaf h4 (h3 · h4)
    unfold it; split <;> rename_i a ho
    · exact hx (fun _ h => (irrefl _ h).elim) (.inl rfl)
    · refine hx (fun h3 _ => ?_) (.inr (L.wl_nf hT (hf.2 _ ho)).2)
      obtain (h | ⟨h4, h5, h6⟩) | ⟨rfl, _⟩ := h
      · obtain ⟨y, h7⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := Θ) (e := f')
        have h8 := hφ _ h3
        rw [kF, ky, h7] at h8
        exact absurd_le h8 (.inl (.inr ⟨rfl, .inl (L.xd_lt hT hf hf' h)⟩))
      · rw [ho] at h6
        cases ho' : f'.o with
        | none =>
          have h8 := hφ _ h3
          rw [kF, ky, it, ho'] at h8
          simp only [xd, h4, h5] at h8
          exact absurd_le h8 (le_P2 (Z_le _))
        | some a' => rw [ho'] at h6; exact hB0 a a' h4 h5 ho ho' (.inr h6)
      · exact hB0 a a rfl rfl ho ho (.inl rfl)

omit L in
theorem G_ap : ∀ {x φ}, Sp m x → G m β cc V φ x → G m β cc V (fun t => φ (ap x t)) y → G m β cc V φ (ap x y)
  | Z, _, _, _, h => h
  | P _ _ _, _, hs, h, h' => ⟨fun i => ⟨(h.1 i).1, G_ap hs.2 (h.1 i).2 h'⟩, (nq hs.1 ·)⟩

omit L in
theorem ky_sp (hm : m < b) : ∀ {σ : List Ent} {θ Θ}, Sp m (ky b m E g θ Θ σ)
  | [], _, _ => trivial
  | _ :: _, _, _ => ⟨by have : b ≤ uu b m := uu_ge; omega, ky_sp hm⟩

/-- 列 `c` の値の葉の条件は、`Θ` に入る葉でも成り立つ -/
theorem Lv.st_mem : ∀ {c : List Ent} {θ Θ}, Tg m Θ → (∀ e, e ∈ c → eO b s e) → (∀ p, p ∈ Θ → I m β (V p.2) p.2) →
    G m β Tt V Tt (kF b m g θ Θ c) → ∀ p, p ∈ (st b m (F b) g θ Θ c).2 → I m β (V p.2) p.2
  | [], _, _, _, _, h, _ => h
  | e :: c, θ, Θ, hT, hc, h, hG => by
    have hm := L.hm
    have hb : b ≤ Of.uu b m := uu_ge
    have he := hc _ List.mem_cons_self
    have h1 := hG.1 (by omega)
    refine st_mem (c := c) (L.tg hT he) (fun e h => hc e (List.mem_cons_of_mem _ h)) ?_ h1.2
    have h2 := h1.1
    unfold it at h2
    unfold nx
    split at h2 <;> rename_i a ho
    · exact h
    · intro p hp
      obtain rfl | hp := List.mem_cons.1 hp
      · exact ((G_at (L.wl_nf hT (he.2 _ ho)).2).1 (h2.1 (by omega)).2 trivial).2
      · exact h p hp

/-- 和の各項の中身の条件から、葉の値の条件が出る -/
theorem Lv.ct_sum {Q : Tm → Prop} (hQ : ∀ u, Q u → u ≠ .zero → Q (tl u)) (h : ∀ u, Q u → Ok b s u → lev u = m + 1 →
      G m β (· < S) (fun _ => (· < S)) β (kF b m g Z [] (stk (MahloOCF.hd u)))) {u : Tm} (hu : Q u) (ho : Ok b s u)
    (hl : lev u ≤ m + 1) : Ct m β S (g u) := by
  generalize hr : u.size = r
  induction r using Nat.strongRecOn generalizing u with
  | _ r ih =>
  subst hr
  obtain hl | hl := Nat.lt_or_eq_of_le hl
  · exact .low (L.gd.nf ho (Nat.le_of_lt hl)).1 (L.low ho (Nat.le_of_lt_succ hl))
  · have h0 : u ≠ .zero := by rintro rfl; cases hl
    rw [L.nd ho hl]
    refine ⟨fun _ => h u hu ho hl, ?_⟩
    obtain h3 | ⟨h3, h4⟩ := (tl_spec ho h0).2.1
    · rw [h3, L.gd.z]; trivial
    · refine ih _ h4 (hQ u hu h0) (h3.mono (Nat.sub_le _ _)) ?_ rfl
      rw [← hl]
      cases u with
      | plus y z => exact MahloOCF.lev_plus (a := y) ho.w
      | _ => exact Nat.zero_le _

omit L in
theorem hd_prin {x : Tm} (h : MahloOCF.isPrincipal x = true) : MahloOCF.hd x = x ∧ tl x = .zero := by
  cases x <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- 小さい項の値が標準形であることから出る、葉の条件 -/
theorem Lv.jv {v : Tm} (hv : Ok b s v) (hp : MahloOCF.isPrincipal v = true) (hl : lev v = m + 1) :
    G m (kF b m g Z [] (stk v) < ·) Tt (fun w => (· < w)) Tt (kF b m g Z [] (stk v)) := by
  have h := (L.gd.nf hv (Nat.le_of_eq hl)).1
  rw [L.nd hv hl, (hd_prin hp).1] at h
  exact h.2.2.2.2

omit L in
theorem st_ext : ∀ {c' c : List Ent} {θ Θ}, ∃ l, (st b m E g θ Θ (c ++ c')).2 = l ++ (st b m E g θ Θ c).2
  | [], c, _, _ => ⟨[], by rw [List.append_nil]; rfl⟩
  | e :: c', c, θ, Θ => by
    have ⟨l, h⟩ := st_ext (c' := c') (c := c ++ [e]) (θ := θ) (Θ := Θ)
    rw [List.append_assoc] at h
    have h' : (st b m E g θ Θ (c ++ [e])).2 = nx b m E g (st b m E g θ Θ c).1 (st b m E g θ Θ c).2 e := by rw [st_app]; rfl
    rw [List.singleton_append, h'] at h
    unfold nx at h
    split at h
    · exact ⟨l, h⟩
    · exact ⟨l ++ [_], by rw [h, List.append_assoc]; rfl⟩

omit L in
theorem clo_ext {l : List (T × T)} (h : Tg m (l ++ Θ)) (h' : v < w) (hw : isNF w) : clo m Θ v < clo m (l ++ Θ) w := by
  have hT : Tg m Θ := by
    clear h'
    induction l with
    | nil => exact h
    | cons a l ih => exact ih h.2.2
  exact lt_le (sadd_lt h') (sadd_le_l (cz_mono (.inl h') h) hT.cz.1 h.cz.1 hw)

omit L in
/-- `c ++ [e]` の前の部分は、全体か `c` の前の部分 -/
theorem split_last {c c1 r : List Ent} (h : c1 ++ r = c ++ [e]) (hr : r ≠ []) : ∃ r', r = r' ++ [e] ∧ c = c1 ++ r' := by
  have h1 := List.dropLast_concat_getLast hr
  rw [← h1, ← List.append_assoc] at h
  have h2 := List.append_inj' h rfl
  exact ⟨r.dropLast, by rw [← (List.cons.inj h2.2).1]; exact h1.symm, h2.1.symm⟩

omit L in
theorem tl_lt {v : Tm} (hv : WNF v) (h0 : v ≠ .zero) : Lt (tl v) v := by
  cases v <;> first | exact MahloOCF.lt_plus_r hv | exact MahloOCF.zero_lt h0

omit L in
theorem trans_le {A B C : Tm} (ha : WNF A) (hb : WNF B) (hc : WNF C) (h : Lt A B) (h' : MahloOCF.Le B C) : Lt A C :=
  h'.elim (· ▸ h) (MahloOCF.transY ha hb hc h)

omit L in
theorem hd_le {v : Tm} (hv : WNF v) : MahloOCF.Le (MahloOCF.hd v) v := by
  cases v <;> first | exact .inr (MahloOCF.lt_plus_leftY hv) | exact .inl rfl

omit L in
theorem cl_lt {y : Tm} (hy : Ok b s y) (ny : nb y) : Cl fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧ Lt u y where
  z := ⟨⟨.zero (Nat.le_trans (MahloOCF.Tm.size_pos _) hy.s), Nat.zero_le _⟩, MahloOCF.zero_lt ny.ne⟩
  p c hc h := by
    have h3 := MahloOCF.lt_predT h.1.1.w hc
    have h4 := h.1.1.pred hc
    exact ⟨⟨h4, Nat.le_trans (MahloOCF.lev_le_of_lt_gen h3) h.1.2⟩, MahloOCF.transY h4.w h.1.1.w hy.w h3 h.2⟩

/-- `x` より小さい項 `w` の値の中身の条件は、`S` 未満でなければならない葉だけを見ればよい -/
theorem Lv.low_G {x w : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) {c : List Ent} (hc : stk x = c ++ [en x])
    (hw : Ok b s w) (hp : MahloOCF.isPrincipal w = true) (hwl : lev w = m + 1) (h : Lt w x)
    (hA : ∀ c1 r', c = c1 ++ r' → ∀ y, Ok b s y → lev y = m + 1 → nb y → stk y = c1 ++ [en y] → MahloOCF.Le y w →
      ∀ u, Ok b s u → lev u ≤ m + 1 → Lt u y → clo m (st b m (F b) g Z [] c1).2 (g u) < S)
    (hB : ∀ c1 f r f' r' a a', stk w = c1 ++ f :: r → stk x = c1 ++ f' :: r' → f.t = f'.t → f.d = f'.d → f.o = some a →
      f'.o = some a' → a = a' ∨ Lt a a' → wl b m (F b) g (st b m (F b) g Z [] c1).2 a < S) :
    G m (kF b m g Z [] (stk x) < ·) (· < S) (fun _ => (· < S)) (kF b m g Z [] (stk x) < ·) (kF b m g Z [] (stk w)) := by
  have hO : ∀ e, e ∈ stk w → eO b s e := fun _ => stk_eO (hw.mono (Nat.le_succ _))
  have hlt : LLt (stk w) (stk x) := MahloOCF.stk_lt hw.w hx.w hp nx'.prin (hwl.trans hl.symm) h
  have hk := L.ky_lt (θ := Z) (Θ := []) trivial hO (fun _ => stk_eO hx) hlt
  refine Bf.G (fun _ => trans hk) (fun _ _ => trivial) (L.jv hw hp hwl) (L.walk trivial hO (fun _ => stk_eO hx) hlt ?_ hB fun _ => id)
  intro c1 f r r' e1 e2 φ
  have hr : r' ≠ [] := by
    rintro rfl
    rw [e1, e2] at hlt
    exact MahloOCF.LLt_nil (MahloOCF.LLt_app hlt fun e he => MahloOCF.stk_eW hw.w (e1 ▸ List.mem_append_left _ he))
  obtain ⟨r'', _, h3⟩ := split_last (e2.symm.trans hc) hr
  obtain ⟨y, ⟨hy, hyl, hyw⟩, ny, h4, rfl⟩ := entry hw hwl e1
  have hT := L.tgs (θ := Z) (Θ := []) trivial (stk_ok (hw.mono (Nat.le_succ _)) e1).1
  have hg := L.gd.clo hT
  exact .of_Wd (Φ := (· < S)) (fun _ => id) (L.wd (P := fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧ Lt u y) (cl_lt hy ny)
    (fun hu hl => (hg.nf hu hl).2) (fun h hu hl => .leaf (hg.nf hu hl).2 (hA c1 r'' h3 y hy hyl ny h4 hyw _ hu hl h.2))
    ((hy.mono (Nat.le_succ _)).node ny).1 ((leafd (hy.mono (Nat.le_succ _)) hyl ny).imp fun u hu => ⟨hu.1, hu.2.1⟩))

/-- 項目 `en x` の `d` の葉の値の条件 -/
theorem Lv.c1 {x : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) {c : List Ent} (hc : stk x = c ++ [en x])
    {u : Tm} (hu : Ok b s u) (hul : lev u ≤ m + 1) (h1 : Lt u x) (h2 : u.size ≤ (en x).d.size) :
    Ct m (kF b m g Z [] (stk x) < ·) (clo m (st b m (F b) g Z [] c).2 (g u)) (g u) := by
  have hcO := stk_ok hx hc
  have hTc := L.tgs (θ := Z) (Θ := []) trivial hcO.1
  have hgu := L.gd.nf hu hul
  refine L.ct_sum (Q := fun v => v = .zero ∨ Ok b s v ∧ MahloOCF.Le v u ∧ v.size ≤ u.size) (fun v hv h0 => ?_)
    (fun v hv ho hvl => ?_) (.inr ⟨hu, .inl rfl, Nat.le_refl _⟩) hu hul
  · obtain ⟨h3, h4, h5⟩ := hv.resolve_left h0
    exact (tl_spec h3 h0).2.1.imp id fun ⟨h6, h7⟩ => ⟨h6.mono (Nat.sub_le _ _),
      .inr (trans_le h6.w h3.w hu.w (tl_lt h3.w h0) h4), by omega⟩
  have h0 : v ≠ .zero := by rintro rfl; cases hvl
  obtain ⟨_, h4, h5⟩ := hv.resolve_left h0
  have hw := (tl_spec ho h0).1
  have hwl : lev (MahloOCF.hd v) = m + 1 := MahloOCF.lev_hd.trans hvl
  have hwu : MahloOCF.Le (MahloOCF.hd v) u := (hd_le ho.w).elim (fun e => by rw [e]; exact h4) fun h => .inr (trans_le hw.1.w ho.w hu.w h h4)
  have hwx := MahloOCF.Le.trans_lt hw.1.w hu.w hx.w hwu h1
  refine L.low_G hx nx' hl hc hw.1 hw.2 hwl hwx ?_ ?_
  · intro c1 r' e y hy hyl ny h6 hyw u' hu' hul' h7
    have h8 := trans_le hu'.w hw.1.w hu.w (trans_le hu'.w hy.w hw.1.w h7 hyw) hwu
    obtain ⟨l, h9⟩ := st_ext (b := b) (m := m) (E := F b) (g := g) (c' := r') (c := c1) (θ := Z) (Θ := [])
    subst e
    rw [h9] at hTc ⊢
    exact clo_ext hTc (L.gd.lt hu' hu hul h8) hgu.1
  · intro c1 f r f' r' a a' e1 e2 ht hd ho' ho'' hle
    by_cases hr : r' = []
    · subst hr
      have h6 := (List.cons.inj (List.append_inj' (e2.symm.trans hc) rfl).2).1
      subst h6
      exact (no_tie nx' (Nat.le_trans h5 h2) (e1 ▸ List.mem_append_right _ List.mem_cons_self) ⟨ht, hd⟩).elim
    obtain ⟨r3, _, h7⟩ := split_last (c1 := c1 ++ [f']) (r := r') (by rw [← hc, e2]; simp) hr
    have hf : eO b s f := stk_eO (hw.1.mono (Nat.le_succ _)) (e1 ▸ List.mem_append_right _ List.mem_cons_self)
    have hf' : eO b s f' := stk_eO hx (e2 ▸ List.mem_append_right _ List.mem_cons_self)
    have hT1 := L.tgs (θ := Z) (Θ := []) trivial (stk_ok hx e2).1
    obtain ⟨l, h9⟩ := st_ext (b := b) (m := m) (E := F b) (g := g) (c' := r3) (c := c1 ++ [f']) (θ := Z) (Θ := [])
    rw [← h7, st_app, st, st, nx, ho''] at h9
    have h8 : wl b m (F b) g (st b m (F b) g Z [] c1).2 a ≤ wl b m (F b) g (st b m (F b) g Z [] c1).2 a' :=
      hle.elim (fun e => .inr (e ▸ rfl)) fun h => .inl (sadd_lt (L.hh_lt (hf.2 _ ho') (hf'.2 _ ho'') h))
    have hgw := L.nd hw.1 hwl
    rw [(hd_prin hw.2).1, e1, kF, ky_app, ← show ap Z (ky b m (F b) g Z [] c1) = ky b m (F b) g Z [] c1 from rfl,
      ← st_fst] at hgw
    have h10 : g (MahloOCF.hd v) ≤ g u := hwu.elim (fun e => .inr (e ▸ rfl)) fun h => .inl (L.gd.lt hw.1 hu hul h)
    have h11 : P m (ap (st b m (F b) g Z [] c1).1 (P (Of.uu b m + 3)
        (xd b m (F b) g (st b m (F b) g Z [] c1).2 f' Z) Z)) Z ≤ g u := by
      refine le_le ?_ h10
      obtain ⟨y, h12⟩ := it_xd (b := b) (m := m) (E := F b) (g := g) (Θ := (st b m (F b) g Z [] c1).2) (e := f)
      rw [hgw]
      refine le_le (le_P1 (ap_le ?_)) (le_P2 (Z_le _))
      rw [ky, h12]
      simp only [xd, ht, hd]
      exact le_le (le_P1 (le_P2 (Z_le _))) (le_P2 (Z_le _))
    have h13 := cz_mono (m := m) (.inr rfl : g u ≤ g u) (h9 ▸ hTc)
    rw [cz, ite_eq_left h11, ← h9] at h13
    exact le_lt (le_le h8 h13) (lt_sadd_l fun e => by rw [e] at h11; exact h11.elim id nofun)

/-- 葉の値は `Ψ` の引数の葉より小さい -/
theorem Lv.g_lt_hh {u : Tm} (hu : Ok b s u) (hul : lev u ≤ m + 1) : g u < hh b m (F b) g a := by
  obtain hl | hl := Nat.lt_or_eq_of_le hul
  · exact lt_le (L.low hu (Nat.le_of_lt_succ hl)) (ge_P .refl)
  · rw [L.nd hu hl]; exact lt_P1 (lt_le ky_idx (le_P1 (Z_le _)))

/-- `Ψ` の引数の葉の条件は、引数の葉の値の条件から出る -/
theorem Lv.hh_ct {Q : Tm → Prop} (hQ : Cl Q) (ha : Ok b s a) (hS : hh b m (F b) g a ≤ S)
    (h : ∀ v, Q v → Ok b s v → lev v ≤ m + 1 → Ct m β S (g v)) (hA : Al (m + 1) Q a) : Ct m β S (hh b m (F b) g a) := by
  have hm := L.hm
  have hb : b ≤ Of.uu b m := uu_ge
  have h1 := (L.wd (Φ := fun t => t < S ∧ I m β (· < S) t) hQ (fun hu hl => (L.gd.nf hu hl).2) (fun {u} hu ho hl =>
    have h2 := lt_le (L.g_lt_hh (a := a) ho hl) hS
    .leaf (L.gd.nf ho hl).2 ⟨h2, Ct.toI (L.gd.nf ho hl).1 (.inl h2) (L.gd.nf ho hl).2 (h u hu ho hl)⟩) ha hA)
  exact ⟨fun _ => ⟨fun _ => ⟨G_of_Wd (fun _ => id) h1, trivial⟩, (nq (by omega) ·)⟩, trivial⟩

omit L in
theorem zc_mem : zc Θ = Z ∨ ∃ p, p ∈ Θ ∧ p.2 = zc Θ := by
  cases Θ with
  | nil => exact .inl rfl
  | cons p => exact .inr ⟨p, List.mem_cons_self, rfl⟩

omit L in
theorem zc_ext {l : List (T × T)} (h : Tg m (l ++ Θ)) : zc Θ ≤ zc (l ++ Θ) := by
  cases Θ with
  | nil => exact Z_le _
  | cons a Θ => exact h.zc.2 a (List.mem_append_right _ List.mem_cons_self)

omit L in
theorem en_size {y : Tm} (hy : WNF y) (ny : nb y) : (en y).d.size < y.size ∧ ∀ a, (en y).o = some a → a.size < y.size := by
  obtain ⟨r, hr⟩ : ∃ r, y.size = r + 1 := ⟨y.size - 1, by have := MahloOCF.Tm.size_pos y; omega⟩
  have h := Ok.node (b := hb y) ⟨hy, Nat.le_refl _, Nat.le_of_eq hr⟩ ny
  exact ⟨by have := h.1.s; omega, fun a e => by have := (h.2.1 a e).s; omega⟩

/-- `x` より大きい `w` の値の葉。`w ∈ C(a, x)` から、`x` と共通でない項目の引数はどれも `a` 未満 -/
theorem Lv.c2_gt {x : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) {c : List Ent} (hc : stk x = c ++ [en x])
    (ho : (en x).o = some a) (hI : ∀ p, p ∈ (st b m (F b) g Z [] c).2 → I m (kF b m g Z [] (stk x) < ·) (· < p.2) p.2)
    (star : ∀ {c1 r'}, c = c1 ++ r' → ∀ {t}, isNF t → t < hh b m (F b) g a →
      sadd (zc (st b m (F b) g Z [] c1).2) t < wl b m (F b) g (st b m (F b) g Z [] c).2 a)
    (ih : ∀ r, r < k → ∀ {v : Tm}, Ok b s v → lev v ≤ m + 1 → MahloOCF.inC v a x = true → v.size = r →
      Ct m (kF b m g Z [] (stk x) < ·) (wl b m (F b) g (st b m (F b) g Z [] c).2 a) (g v))
    {w : Tm} (hw : Ok b s w) (hp : MahloOCF.isPrincipal w = true) (hwl : lev w = m + 1) (hwC : MahloOCF.inC w a x = true)
    (hws : w.size ≤ k) (h : Lt x w) :
    Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < wl b m (F b) g (st b m (F b) g Z [] c).2 a ∧
      I m (kF b m g Z [] (stk x) < ·) (· < wl b m (F b) g (st b m (F b) g Z [] c).2 a) t) (kF b m g Z [] (stk w)) := by
  have hcO := stk_ok hx hc
  have hTc := L.tgs (θ := Z) (Θ := []) trivial hcO.1
  have ha := (stk_eO hx (hc ▸ List.mem_append_right _ List.mem_cons_self) : eO b s (en x)).2 _ ho
  have hh_nf := L.hh_nf ha
  have hSh : hh b m (F b) g a ≤ wl b m (F b) g (st b m (F b) g Z [] c).2 a := le_sadd_r hh_nf
  generalize hS : wl b m (F b) g (st b m (F b) g Z [] c).2 a = S at *
  suffices H : ∀ r c1, stk w = c1 ++ r →
      ((∀ {t}, isNF t → t < hh b m (F b) g a → sadd (zc (st b m (F b) g Z [] c1).2) t < S) ∧
        ∀ p, p ∈ (st b m (F b) g Z [] c1).2 → Ct m (kF b m g Z [] (stk x) < ·) S p.2) →
      Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < S ∧ I m (kF b m g Z [] (stk x) < ·) (· < S) t)
        (ky b m (F b) g (st b m (F b) g Z [] c1).1 (st b m (F b) g Z [] c1).2 r) from
    H _ [] rfl ⟨fun _ h => lt_le h hSh, nofun⟩
  intro r
  induction r with
  | nil => exact fun _ _ _ => trivial
  | cons f r ihr =>
    intro c1 e1 ⟨h1, h2⟩
    have hm := L.hm
    have hb : b ≤ Of.uu b m := uu_ge
    obtain ⟨y, ⟨hy, hyl, hys, hyC⟩, ny, h3, rfl⟩ := MahloOCF.stk_pre
      (Q := fun y => Ok b s y ∧ lev y = m + 1 ∧ y.size ≤ w.size ∧ MahloOCF.inC y a x = true)
      (fun y ⟨h1, h2, h3, h4⟩ ny h0 => ⟨h1.par ny, ((MahloOCF.par_spec h1.w ny).resolve_left h0).2.2.1.trans h2,
        by have := MahloOCF.size_par ny; omega, MahloOCF.inC_par hx.w h1.w ny h4 h0⟩)
      ⟨hw, hwl, Nat.le_refl _, hwC⟩ e1
    have hyO : Ok b (s + 1) y := hy.mono (Nat.le_succ _)
    have he : eO b s (en y) := stk_eO hyO (h3 ▸ List.mem_append_right _ List.mem_cons_self)
    have ⟨hs1, hs2⟩ := en_size hy.w ny
    have hT := L.tgs (θ := Z) (Θ := []) trivial (stk_ok hyO h3).1
    have hg := L.gd.clo hT
    have hs0 : 1 ≤ s := Nat.le_trans (MahloOCF.Tm.size_pos _) hy.s
    have ⟨hC1, hC2⟩ := MahloOCF.inC_en ha.w hx.w hy.w ny (hyl.trans hl.symm) hyC
    -- 次の状態
    have hn : (∀ {t}, isNF t → t < hh b m (F b) g a → sadd (zc (st b m (F b) g Z [] (c1 ++ [en y])).2) t < S) ∧
        ∀ p, p ∈ (st b m (F b) g Z [] (c1 ++ [en y])).2 → Ct m (kF b m g Z [] (stk x) < ·) S p.2 := by
      cases ho1 : (en y).o with
      | none => rw [st_app, st, st, nx, ho1]; exact ⟨h1, h2⟩
      | some a1 =>
      have ha1 := he.2 _ ho1
      obtain hlt | hlt := MahloOCF.stk_bd hx.w nx' hw.w (hwl.trans hl.symm) hwC e1 ho1
      · have h5 := L.hh_lt ha1 ha hlt
        have h6 : Ct m (kF b m g Z [] (stk x) < ·) S (hh b m (F b) g a1) :=
          L.hh_ct (Q := fun u => WNF u ∧ u.size ≤ a1.size ∧ MahloOCF.inC u a x = true)
            ⟨⟨WNF.zero, MahloOCF.Tm.size_pos _, MahloOCF.inC_zero _ _⟩, fun u hu ⟨h1, h2, h3⟩ => ⟨MahloOCF.predT_WNF h1 hu,
              by have := MahloOCF.size_predT_of_isSucc hu; omega, MahloOCF.inC_pred h1 hu h3⟩⟩ ha1 (.inl (lt_le h5 hSh))
            (fun v hv ho' hul => ih _ (by have := hs2 a1 ho1; have := hv.2.1; omega) ho' hul hv.2.2 rfl)
            (((Al.of (n := m + 1) ⟨ha1.w, ha1.b, Nat.le_refl _⟩).and (hl ▸ Al.inC (hC2 a1 ho1 hlt))).imp
              fun u hu => ⟨hu.1.1.w, hu.1.1.s, hu.2⟩)
        rw [st_app, st, st, nx, ho1]
        refine ⟨fun ht hta => ?_, fun p hp' => ?_⟩
        · show sadd (sadd _ _) _ < S
          rw [sadd_assoc]
          exact h1 (sadd_nf (L.hh_nf ha1) ht) (sadd_prin h5 hta)
        · obtain rfl | hp' := List.mem_cons.1 hp'
          · exact Ct.sadd (zc_mem.elim (fun e => by rw [e]; trivial) fun ⟨p, hp, e⟩ => e ▸ h2 p hp) h6
          · exact h2 p hp'
      · have h12 : ∀ e, e ∈ c1 ++ [en y] → e ∈ stk w := fun e he => e1 ▸ List.mem_append.2 ((List.mem_append.1 he).imp id
          fun h => by rw [List.mem_singleton.1 h]; exact List.mem_cons_self)
        obtain ⟨g', r'', e4⟩ := MahloOCF.LLt_between (τ := stk x) (r := r) (fun _ => MahloOCF.stk_eW hx.w)
          (fun e he => MahloOCF.stk_eW hw.w (h12 e he)) hlt
          (e1 ▸ MahloOCF.stk_lt hx.w hw.w nx'.prin hp (hl.trans hwl.symm) h)
        obtain ⟨r3, _, h7⟩ := split_last (c1 := c1 ++ [en y]) (r := g' :: r'') (by rw [← hc, e4]; simp) nofun
        refine ⟨star h7, fun p hp' => ?_⟩
        obtain ⟨l, h9⟩ := st_ext (b := b) (m := m) (E := F b) (g := g) (c' := r3) (c := c1 ++ [en y]) (θ := Z) (Θ := [])
        have h10 : p ∈ (st b m (F b) g Z [] c).2 := by rw [h7, h9]; exact List.mem_append_right _ hp'
        have h11 := hTc.nf h10
        exact (Ct.of_H h11.1 h11.2 (hI p h10)).mono (fun _ => id) (le_le (hTc.zc.2 p h10) (hS ▸ le_sadd_l))
    have h4 := ihr (c1 ++ [en y]) (by rw [e1]; simp) hn
    -- `d` の葉
    have hD : Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < S ∧ I m (kF b m g Z [] (stk x) < ·) (· < S) t)
        (F b (m + 1) (fun u => clo m (st b m (F b) g Z [] c1).2 (g u)) (en y).d) := by
      refine (L.wd (P := fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧ u.size ≤ (en y).d.size ∧ MahloOCF.inC u a x = true)
        ⟨⟨⟨.zero hs0, Nat.zero_le _⟩, MahloOCF.Tm.size_pos _, MahloOCF.inC_zero _ _⟩, fun u hu ⟨⟨h1, h2⟩, h3, h4⟩ =>
          ⟨⟨h1.pred hu, Nat.le_trans (MahloOCF.lev_le_of_lt_gen (MahloOCF.lt_predT h1.w hu)) h2⟩,
            by have := MahloOCF.size_predT_of_isSucc hu; omega, MahloOCF.inC_pred h1.w hu h4⟩⟩
        (fun hu hl => (hg.nf hu hl).2) (fun {u} hu ho hul => ?_) he.1 ?_).mono (ge_P (by omega)) fun _ => id
      · have h5 := L.gd.nf ho hul
        have h6 := le_lt (sadd_le_l (hT.cz (v := g u)).2.2 hT.cz.1 hT.zc.1.1 h5.1) (h1 h5.1 (L.g_lt_hh ho hul))
        have h7 := hg.nf ho hul
        exact .leaf h7.2 ⟨h6, Ct.toI h7.1 (.inl h6) h7.2 (Ct.sadd
          (cz_mem.elim (fun e => by rw [e]; trivial) fun ⟨p, hp, e, _⟩ => e ▸ h2 p hp)
          (ih _ (by have := hu.2.1; omega) ho hul hu.2.2 rfl))⟩
      · exact ((leafd hyO hyl ny).and (hl ▸ hC1 : Al (m + 1) (fun u => WNF u → MahloOCF.inC u a x = true) _)).imp
          fun u hu => ⟨hu.1.1, hu.1.2.2, hu.2 hu.1.1.1.w⟩
    rw [st_app] at h4 hn
    have ht : (en y).t ≤ 2 := (ents (P := fun _ => True) (n := 0) ⟨trivial, fun _ _ _ => trivial⟩ hyO (by omega) al_true
      (h3 ▸ List.mem_append_right _ List.mem_cons_self : en y ∈ stk y)).1
    have hx1 : ∀ {t}, Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < S ∧ I m (kF b m g Z [] (stk x) < ·) (· < S) t) t →
        xd b m (F b) g (st b m (F b) g Z [] c1).2 (en y) t < P (Of.uu b m + 4) Z Z ∧
        Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < S ∧ I m (kF b m g Z [] (stk x) < ·) (· < S) t)
          (xd b m (F b) g (st b m (F b) g Z [] c1).2 (en y) t) := fun h =>
      ⟨P_lt (by omega), fun _ => ⟨lt_le (F_idx (fun hu hl => (hg.nf hu hl).2) L.hm he.1
        (Nat.le_trans MahloOCF.lev_hb he.1.b)) (ge_P (by omega)), hD, h⟩, (nq (by omega) ·)⟩
    have hit : it b m (F b) g (st b m (F b) g Z [] c1).2 (en y) < P (Of.uu b m + 4) Z Z ∧
        Wd m (P (Of.uu b m + 4) Z Z) (fun t => t < S ∧ I m (kF b m g Z [] (stk x) < ·) (· < S) t)
          (it b m (F b) g (st b m (F b) g Z [] c1).2 (en y)) := by
      unfold it; split <;> rename_i a1 ho1
      · exact hx1 ⟨fun _ => ⟨trivial, trivial, trivial⟩, (nq (Nat.lt_succ_self _) ·)⟩
      · have h5 := L.wl_nf hT (he.2 _ ho1)
        rw [st, st, nx, ho1] at hn
        have h6 := hn.1 (t := Z) trivial trivial
        rw [sadd_Z] at h6
        exact hx1 (.leaf h5.2 ⟨h6, Ct.toI h5.1 (.inl h6) h5.2 (hn.2 _ List.mem_cons_self)⟩)
    exact ⟨fun _ => ⟨hit.1, hit.2, h4⟩, (nq (by omega) ·)⟩

/-- `Ψ_π(a)` の引数 `a` の葉の値の条件 -/
theorem Lv.c2 {x : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) {c : List Ent} (hc : stk x = c ++ [en x])
    (ho : (en x).o = some a) (hI : ∀ p, p ∈ (st b m (F b) g Z [] c).2 → I m (kF b m g Z [] (stk x) < ·) (· < p.2) p.2)
    {v : Tm} (hv : Ok b s v) (hvl : lev v ≤ m + 1) (hC : MahloOCF.inC v a x = true) :
    Ct m (kF b m g Z [] (stk x) < ·) (wl b m (F b) g (st b m (F b) g Z [] c).2 a) (g v) := by
  generalize hr : v.size = r
  induction r using Nat.strongRecOn generalizing v with
  | _ r ih =>
  subst hr
  have hcO := stk_ok hx hc
  have hTc := L.tgs (θ := Z) (Θ := []) trivial hcO.1
  have ha := (stk_eO hx (hc ▸ List.mem_append_right _ List.mem_cons_self) : eO b s (en x)).2 _ ho
  have hh_nf := L.hh_nf ha
  -- 前の部分の `Θ` に、`a` の葉より小さい葉を足しても `S` 未満
  have star : ∀ {c1 r'}, c = c1 ++ r' → ∀ {t}, isNF t → t < hh b m (F b) g a →
      sadd (zc (st b m (F b) g Z [] c1).2) t < wl b m (F b) g (st b m (F b) g Z [] c).2 a := by
    intro c1 r' e t ht hta
    obtain ⟨l, h9⟩ := st_ext (b := b) (m := m) (E := F b) (g := g) (c' := r') (c := c1) (θ := Z) (Θ := [])
    subst e
    have hT1 := L.tgs (θ := Z) (Θ := []) trivial fun e he => hcO.1 e (List.mem_append_left r' he)
    rw [h9] at hTc ⊢
    exact lt_le (sadd_lt hta) (sadd_le_l (zc_ext hTc) hT1.zc.1.1 hTc.zc.1.1 hh_nf)
  refine L.ct_sum (Q := fun u => u = .zero ∨ Ok b s u ∧ u.size ≤ v.size ∧ MahloOCF.inC u a x = true) (fun u hu h0 => ?_)
    (fun u hu ho' hul => ?_) (.inr ⟨hv, Nat.le_refl _, hC⟩) hv hvl
  · obtain ⟨h3, h4, h5⟩ := hu.resolve_left h0
    refine (tl_spec h3 h0).2.1.imp id fun ⟨h6, h7⟩ => ⟨h6.mono (Nat.sub_le _ _), by omega, ?_⟩
    cases u with
    | plus y z => rw [MahloOCF.inC_plus, Bool.and_eq_true] at h5; exact h5.2
    | _ => exact MahloOCF.inC_zero _ _
  have h0 : u ≠ .zero := by rintro rfl; cases hul
  obtain ⟨_, h4, h5⟩ := hu.resolve_left h0
  have hw := (tl_spec ho' h0).1
  have hwl : lev (MahloOCF.hd u) = m + 1 := MahloOCF.lev_hd.trans hul
  have hwC : MahloOCF.inC (MahloOCF.hd u) a x = true := by
    cases u with
    | plus y z => rw [MahloOCF.inC_plus, Bool.and_eq_true] at h5; exact h5.1
    | _ => exact h5
  have hws : (MahloOCF.hd u).size ≤ v.size := Nat.le_trans MahloOCF.size_hd h4
  obtain h | h | h := MahloOCF.triY hw.1.w hx.w
  · refine L.low_G hx nx' hl hc hw.1 hw.2 hwl h ?_ ?_
    · intro c1 r' e y hy hyl ny h6 hyw u' hu' hul' h7
      have hT1 := L.tgs (θ := Z) (Θ := []) trivial fun e' he => hcO.1 e' (e ▸ List.mem_append_left r' he)
      exact le_lt (sadd_le_l hT1.cz.2.2 hT1.cz.1 hT1.zc.1.1 (L.gd.nf hu' hul').1) (star e (L.gd.nf hu' hul').1 (L.g_lt_hh hu' hul'))
    · intro c1 f r f' r' a1 a' e1 e2 ht hd ho1 ho2 hle
      have hf : eO b s f := stk_eO (hw.1.mono (Nat.le_succ _)) (e1 ▸ List.mem_append_right _ List.mem_cons_self)
      have hf' : eO b s f' := stk_eO hx (e2 ▸ List.mem_append_right _ List.mem_cons_self)
      by_cases hr : r' = []
      · subst hr
        have h6 := List.append_inj' (e2.symm.trans hc) rfl
        have h7 := (List.cons.inj h6.2).1
        have h8 := h6.1
        subst h7 h8
        obtain rfl : a' = a := Option.some.inj (ho2.symm.trans ho)
        obtain rfl | hlt := hle
        · have h9 : f = en x := by
            obtain ⟨_, _, _⟩ := f
            simp only at ht hd ho1
            subst ht hd
            rw [ho1, ← ho]
          subst h9
          have h10 := MahloOCF.stk_lt hw.1.w hx.w hw.2 nx'.prin (hwl.trans hl.symm) h
          rw [e1, hc] at h10
          exact ((MahloOCF.LLt_app h10 fun e he => MahloOCF.stk_eW hw.1.w (e1 ▸ List.mem_append_left _ he)).elim
            MahloOCF.eLt_irrefl fun h => MahloOCF.LLt_nil h.2).elim
        · exact sadd_lt (L.hh_lt (hf.2 _ ho1) ha hlt)
      · obtain ⟨r3, _, h7⟩ := split_last (c1 := c1 ++ [f']) (r := r') (by rw [← hc, e2]; simp) hr
        have h8 := star h7 (t := Z) trivial trivial
        rw [sadd_Z, st_app, st, st, nx, ho2] at h8
        refine le_lt ?_ h8
        exact hle.elim (fun e => .inr (e ▸ rfl)) fun h => .inl (sadd_lt (L.hh_lt (hf.2 _ ho1) (hf'.2 _ ho2) h))
  · rw [h] at hwC
    cases x with
    | Psi π d =>
      obtain rfl : d = a := by cases π <;> exact Option.some.inj ho
      exact ((MahloOCF.inC_psi_iff.1 hwC).elim (MahloOCF.Lt.irrefl _) fun h => MahloOCF.Lt.irrefl _ h.2.2).elim
    | Om | Xi => cases ho
    | _ => exact nx'.elim
  · exact G_of_Wd (fun _ => id) (L.c2_gt hx nx' hl hc ho hI star ih hw.1 hw.2 hwl hwC hws h)

/-- 崩壊の引数の条件 -/
theorem Lv.key_J {x : Tm} (hx : Ok b (s + 1) x) (nx' : nb x) (hl : lev x = m + 1) :
    J m (kF b m g Z [] (stk x) < ·) (kF b m g Z [] (stk x)) := by
  have hm := L.hm
  have hb : b ≤ Of.uu b m := uu_ge
  have hxn := hx.node nx'
  obtain ⟨c, hc, hcy⟩ := MahloOCF.stk_snoc (Q := fun y => Ok b s y ∧ lev y = m + 1)
    (fun y ⟨h1, h2⟩ ny h0 => ⟨h1.par ny, ((MahloOCF.par_spec h1.w ny).resolve_left h0).2.2.1.trans h2⟩)
    (fun h0 => ⟨hxn.2.2, ((MahloOCF.par_spec hx.w nx').resolve_left h0).2.2.1.trans hl⟩) nx'
  have hcO := stk_ok hx hc
  have hTc := L.tgs (θ := Z) (Θ := []) trivial hcO.1
  have he := hcO.2 _ List.mem_cons_self
  have hk : kF b m g Z [] (stk x) = ap (kF b m g Z [] c) (P (Of.uu b m + 3)
      (it b m (F b) g (st b m (F b) g Z [] c).2 (en x)) Z) := by rw [hc, kF, ky_app]; rfl
  have hc' : kF b m g Z [] c < kF b m g Z [] (stk x) :=
    lt_le (le_lt (.inr ap_Z.symm) (ap_lt (z := P _ _ _) trivial)) (.inr hk.symm)
  have hG : G m (kF b m g Z [] (stk x) < ·) Tt (fun w => (· < w)) Tt (kF b m g Z [] c) := by
    obtain rfl | ⟨y, ⟨hy, hyl⟩, ny, rfl, _⟩ := hcy
    · trivial
    · exact mono_β (fun _ => trans hc') (L.jv hy ny.prin hyl)
  have hI := L.st_mem (θ := Z) (Θ := []) trivial hcO.1 nofun hG
  have hp : ∀ p, p ∈ (st b m (F b) g Z [] c).2 → Ct m (kF b m g Z [] (stk x) < ·) p.2 p.2 := fun p hp =>
    Ct.of_H (hTc.nf hp).1 (hTc.nf hp).2 (hI p hp)
  have hs0 : 1 ≤ s := Nat.le_trans (MahloOCF.Tm.size_pos _) he.1.s
  have hg := L.gd.clo hTc
  suffices H : Wd m (P (Of.uu b m + 1) Z Z) (fun t => I m (kF b m g Z [] (stk x) < ·) (· < t) t)
      (F b (m + 1) (fun u => clo m (st b m (F b) g Z [] c).2 (g u)) (en x).d) ∧ ∀ a, (en x).o = some a →
      I m (kF b m g Z [] (stk x) < ·) (· < wl b m (F b) g (st b m (F b) g Z [] c).2 a)
        (wl b m (F b) g (st b m (F b) g Z [] c).2 a) by
    rw [show J m (kF b m g Z [] (stk x) < ·) (kF b m g Z [] (stk x)) = J m (kF b m g Z [] (stk x) < ·) (ap (kF b m g Z [] c)
      (P (Of.uu b m + 3) (it b m (F b) g (st b m (F b) g Z [] c).2 (en x)) Z)) from congrArg _ hk]
    refine G_ap (ky_sp hm) hG ⟨fun _ => ⟨?_, trivial⟩, (nq (by omega) ·)⟩
    unfold it; split <;> rename_i a ho
    · exact ⟨fun _ => ⟨G_of_Wd (fun _ h => ⟨trivial, h⟩) H.1, ⟨fun _ => ⟨trivial, trivial⟩, (nq (Nat.lt_succ_self _) ·)⟩⟩,
        (nq (by omega) ·)⟩
    · exact ⟨fun _ => ⟨G_of_Wd (fun _ h => ⟨trivial, h⟩) H.1, (G_at (L.wl_nf hTc (he.2 _ ho)).2).2 fun _ =>
        ⟨fun _ => trivial, H.2 a ho⟩⟩, (nq (by omega) ·)⟩
  constructor
  · refine L.wd (P := fun u => (Ok b s u ∧ lev u ≤ m + 1) ∧ Lt u x ∧ u.size ≤ (en x).d.size)
      ⟨⟨⟨.zero hs0, Nat.zero_le _⟩, MahloOCF.zero_lt nx'.ne, MahloOCF.Tm.size_pos _⟩, fun u hu ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
      (fun hu hl => (hg.nf hu hl).2) (fun {u} hu ho hul => ?_) he.1 (leafd hx hl nx')
    · have h5 := MahloOCF.lt_predT h1.w hu
      have h6 := h1.pred hu
      exact ⟨⟨h6, Nat.le_trans (MahloOCF.lev_le_of_lt_gen h5) h2⟩, MahloOCF.transY h6.w h1.w hx.w h5 h3,
        by have := MahloOCF.size_predT_of_isSucc hu; omega⟩
    · have h7 := hg.nf ho hul
      exact .leaf h7.2 (Ct.toI h7.1 (.inr rfl) h7.2 (Ct.sadd (cz_mem.elim (fun e => by rw [e]; trivial)
        fun ⟨p, h8, e, _⟩ => e ▸ (hp p h8).mono (fun _ => id) (e ▸ le_sadd_l)) (L.c1 hx nx' hl hc ho hul hu.2.1 hu.2.2)))
  · intro a ho
    have ha := he.2 _ ho
    have h1 := L.wl_nf hTc ha
    refine Ct.toI h1.1 (.inr rfl) h1.2 (Ct.sadd (zc_mem.elim (fun e => by rw [e]; trivial)
      fun ⟨p, h8, e⟩ => e ▸ (hp p h8).mono (fun _ => id) (e ▸ le_sadd_l)) ?_)
    refine L.hh_ct (Q := fun u => WNF u ∧ MahloOCF.inC u a x = true) ⟨⟨WNF.zero, MahloOCF.inC_zero _ _⟩, fun u hu h =>
      ⟨MahloOCF.predT_WNF h.1 hu, MahloOCF.inC_pred h.1 hu h.2⟩⟩ ha (le_sadd_r (L.hh_nf ha))
      (fun v hv ho' hul => L.c2 hx nx' hl hc ho hI ho' hul hv.2) ?_
    have hC : MahloOCF.inC a a x = true := by
      cases x with
      | Psi π d =>
        obtain rfl : d = a := by cases π <;> exact Option.some.inj ho
        exact hx.w.psi.Ca
      | Om | Xi => cases ho
      | _ => exact nx'.elim
    exact ((Al.of (n := m + 1) ha).and (hl ▸ Al.inC hC)).imp fun u hu => ⟨hu.1.1.w, hu.2⟩

end

/-! ### 帰納 -/

/-- 標準形になることの、大きさについての帰納の一段 -/
theorem Mn.nf_succ (h : Mn b s) (hg : Gd b (s + 1) n ρ) {x : Tm} (hx : Ok b (s + 1) x) : isNF (F b n ρ x) := by
  have hg' : Gd b s n ρ := ⟨hg.z, fun hu => hg.nf (hu.mono (Nat.le_succ _)), fun hu hv =>
    hg.lt (hu.mono (Nat.le_succ _)) (hv.mono (Nat.le_succ _))⟩
  by_cases hn : lev x ≤ n
  · rw [F_leaf hn]; exact (hg.nf hx hn).1
  have hn := Nat.lt_of_not_le hn
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = lev x := ⟨lev x - 1, by omega⟩
  have L := h.lv hg' (m := m) (by omega) (hm ▸ Nat.le_trans MahloOCF.lev_hb hx.b)
  have h0 : x ≠ .zero := by rintro rfl; cases hm
  have hx' := tl_spec hx h0
  have hd := hx'.1.1
  have hdl : lev (MahloOCF.hd x) = m + 1 := MahloOCF.lev_hd.trans hm.symm
  have h1 : F b n ρ (tl x) < F b n ρ x := h.lt_succ hg (hx'.2.1.elim (fun e => e ▸ .zero (Nat.succ_le_succ (Nat.zero_le _)))
    (·.1.mono (Nat.le_succ _))) hx (tl_lt hx.w h0)
  have h2 : isNF (F b n ρ (tl x)) := hx'.2.1.elim (fun e => by rw [e, F_leaf (Nat.zero_le _), hg.z]; trivial) fun e => (h hg').1 e.1
  rw [F_hd hg.z hx.w hm (by omega)] at h1 ⊢
  obtain nx' | ⟨k, e⟩ := MahloOCF.nb_or_M hx'.1.2
  · exact ⟨L.key_nf hd hdl, h2, h1, fun l hl => L.key_H hd nx' hdl hl, L.key_J hd nx' hdl⟩
  · rw [e, MahloOCF.stk_M] at h1 ⊢; exact ⟨trivial, h2, h1, fun _ _ => trivial, trivial⟩

theorem main (b : Nat) : ∀ s, Mn b s
  | 0 => fun _ => ⟨fun h => absurd h.s (Nat.not_le_of_lt (MahloOCF.Tm.size_pos _)),
      fun h => absurd h.s (Nat.not_le_of_lt (MahloOCF.Tm.size_pos _))⟩
  | s + 1 => fun hg => ⟨Mn.nf_succ (main b s) hg, Mn.lt_succ (main b s) hg⟩

/-! ### 可算な項の番号の上限 -/

/-- 可算な主要項は `Ψ_{Ω_0}(a)` の形 -/
theorem cnt_prin {x : Tm} (hx : WNF x) (hp : MahloOCF.isPrincipal x = true) (h : Lt x (.Om .zero)) :
    ∃ a, x = .Psi (.Om .zero) a := by
  have hF : MahloOCF.IsOF x → False := fun h1 => MahloOCF.Lt.irrefl _ (MahloOCF.transY hx WNF.om_zero hx h
    ((MahloOCF.lt_om_OFG h1 hx).2 (MahloOCF.zero_lt fun e => by subst e; cases h1.lev_pos hx)))
  cases x with
  | zero | plus => cases hp
  | M n => have h1 := MahloOCF.lev_le_of_lt_gen h; have h2 := hx.M; simp only [lev] at h1; exfalso; omega
  | Om c => exact absurd (MahloOCF.lt_om_iffG.1 h) (MahloOCF.not_lt_zero _)
  | Xi n a => exact (hF (.inl ⟨_, _, rfl⟩)).elim
  | Psi π a =>
    obtain rfl | ⟨c, rfl, hc⟩ | ⟨n, p, rfl⟩ := hx.psi.tgt
    · exact ⟨a, rfl⟩
    · exact (MahloOCF.Lt.irrefl _ (MahloOCF.transY hx WNF.om_zero hx h (MahloOCF.lt_om_psiOmG.2 (MahloOCF.zero_lt
        fun e => by subst e; cases hc)))).elim
    · exact (hF (.inr ⟨_, _, _, rfl⟩)).elim

/-- 可算な項の先頭 `Ψ_{Ω_0}(a)` の引数の階 -/
def cap (x : Tm) : Nat :=
  match MahloOCF.hd x with
  | .Psi _ a => max 1 (lev a)
  | _ => 0

theorem cap_mono {x y : Tm} (hx : WNF x) (hy : WNF y) (h : Lt x y) (h0 : Lt y (.Om .zero)) : cap x ≤ cap y := by
  by_cases hZ : x = .zero
  · subst hZ; exact Nat.zero_le _
  have hx' : Ok (max (hb x) (hb y)) (max x.size y.size) x := ⟨hx, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  have hy' : Ok (max (hb x) (hb y)) (max x.size y.size) y := ⟨hy, Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  have hyZ : y ≠ .zero := fun e => MahloOCF.not_lt_zero x (e ▸ h)
  have h1 := (tl_spec hx' hZ).1
  have h2 := (tl_spec hy' hyZ).1
  unfold cap
  obtain h3 | h3 := lt_hd_tl hx' hy' hZ h
  · obtain ⟨a, e⟩ := cnt_prin h1.1.w h1.2 ((MahloOCF.hd_lt hx rfl hZ).2 (MahloOCF.transY hx hy WNF.om_zero h h0))
    obtain ⟨a', e'⟩ := cnt_prin h2.1.w h2.2 ((MahloOCF.hd_lt hy rfl hyZ).2 h0)
    rw [e, e'] at h3 ⊢
    have := MahloOCF.lev_le_of_lt_gen (MahloOCF.lt_psi_psi_same.1 h3)
    simp only; omega
  · rw [h3.1]; exact Nat.le_refl _

theorem cap_le {x : Tm} (hx : WNF x) : cap x ≤ hb x := by
  have H : ∀ {y}, WNF y → (match y with | Tm.Psi _ a => max 1 (lev a) | _ => 0) ≤ hb y := fun {y} hy => by
    cases y with
    | Psi π a =>
      have h1 : 1 ≤ lev π := MahloOCF.lev_posY hy.psi.piF fun e => by have := hy.psi.tgt.isRegTerm; subst e; cases this
      have h2 := MahloOCF.lev_hb (x := π)
      have h3 := MahloOCF.lev_hb (x := a)
      simp only [hb]; omega
    | _ => exact Nat.zero_le _
  cases x with
  | plus a b => exact Nat.le_trans (H hx.plus.1) (Nat.le_max_left _ _)
  | _ => exact H hx

theorem hb_cap : ∀ k, (∀ x, x.size ≤ k → WNF x → Lt x (.Om .zero) → hb x ≤ cap x) ∧
    ∀ v, v.size ≤ k → ∀ {a}, WNF (.Psi (.Om .zero) a) → WNF v → MahloOCF.inC v a (.Psi (.Om .zero) a) = true →
      hb v ≤ max (max 1 (lev a)) (lev v)
  | 0 => ⟨fun x h => absurd h (Nat.not_le_of_lt (MahloOCF.Tm.size_pos _)), fun x h => absurd h (Nat.not_le_of_lt (MahloOCF.Tm.size_pos _))⟩
  | k + 1 => by
    have ⟨ih1, ih2⟩ := hb_cap k
    have H : ∀ x, x.size ≤ k + 1 → WNF x → Lt x (.Om .zero) → hb x ≤ cap x := by
      intro x hk hx h
      by_cases hp : MahloOCF.isPrincipal x = true
      · obtain ⟨a, rfl⟩ := cnt_prin hx hp h
        have := ih2 a (by simp only [Tm.size] at hk; omega) hx hx.psi.aF hx.psi.Ca
        show max (hb (.Om .zero)) (hb a) ≤ max 1 (lev a)
        simp only [hb]; omega
      · cases x with
        | zero => exact Nat.le_refl _
        | plus a b =>
          have ⟨h1, h2, h3, _⟩ := hx.plus
          simp only [Tm.size] at hk
          have h4 := ih1 a (by omega) h1 (MahloOCF.transY h1 hx WNF.om_zero (MahloOCF.lt_plus_leftY hx) h)
          have h5 := ih1 b (by omega) h2 (MahloOCF.transY h2 hx WNF.om_zero (MahloOCF.lt_plus_r hx) h)
          have h6 := cap_mono h2 hx (MahloOCF.lt_plus_r hx) h
          have h7 : cap a = cap (.plus a b) := by unfold cap; rw [(hd_prin h3).1]; rfl
          exact Nat.max_le.2 ⟨h7 ▸ h4, Nat.le_trans h5 h6⟩
        | _ => exact absurd rfl hp
    refine ⟨H, fun v hk a hx hv hC => ?_⟩
    have hx0 : Lt (.Psi (.Om .zero) a) (.Om .zero) := MahloOCF.lt_psiOm_om_self _ _
    have hlt : Lt v (.Psi (.Om .zero) a) → hb v ≤ max (max 1 (lev a)) (lev v) := fun h =>
      Nat.le_trans (H v hk hv (MahloOCF.transY hv hx WNF.om_zero h hx0)) (Nat.le_trans (cap_mono hv hx h hx0) (Nat.le_max_left _ _))
    cases v with
    | zero => exact Nat.zero_le _
    | M n => exact Nat.le_max_right _ _
    | plus c d =>
      rw [MahloOCF.inC_plus, Bool.and_eq_true] at hC
      simp only [Tm.size] at hk
      have h1 := ih2 c (by omega) hx hv.plus.1 hC.1
      have h2 := ih2 d (by omega) hx hv.plus.2.1 hC.2
      have h3 := MahloOCF.lev_plus hv
      simp only [hb, lev]; omega
    | Om c =>
      rw [MahloOCF.inC_om] at hC
      simp only [Tm.size] at hk
      have h1 := ih2 c (by omega) hx hv.om.1 hC
      simp only [hb, lev]; omega
    | Xi n c =>
      obtain h | ⟨h1, h2⟩ := MahloOCF.inC_xi_iff.1 hC
      · exact hlt h
      simp only [Tm.size] at hk
      have h1 := ih2 c (by omega) hx hv.xi.2.1 h1
      have h2 := MahloOCF.lev_le_of_lt_gen h2
      simp only [hb, lev]; omega
    | Psi π c =>
      obtain h | ⟨h0, h1, h2⟩ := MahloOCF.inC_psi_iff.1 hC
      · exact hlt h
      simp only [Tm.size] at hk
      have h0 := ih2 π (by omega) hx hv.psi.piF h0
      have h1 := ih2 c (by omega) hx hv.psi.aF h1
      have h2 := MahloOCF.lev_le_of_lt_gen h2
      simp only [hb, lev]; omega

theorem hb_mono {x y : Tm} (hx : WNF x) (hy : WNF y) (h : Lt x y) (h0 : Lt y (.Om .zero)) : hb x ≤ hb y :=
  Nat.le_trans ((hb_cap _).1 x (Nat.le_refl _) hx (MahloOCF.transY hx hy WNF.om_zero h h0))
    (Nat.le_trans (cap_mono hx hy h h0) (cap_le hy))

/-! ### 値の添字の上限 -/

theorem top_ap : top (ap x y) ≤ max (top x) (top y) := by
  induction x with
  | Z => exact Nat.le_max_right _ _
  | P i q r _ ih => simp only [ap, top]; omega

theorem top_sadd : top (sadd x y) ≤ max (top x) (top y) := by
  induction x with
  | Z => exact Nat.le_max_right _ _
  | P i q r _ ih => rw [Of.sadd]; split <;> simp only [top] <;> omega

theorem top_ky (hm : m < b) (hz : g .zero = Z) (hg : ∀ {u}, Ok b s u → top (g u) ≤ 5 * b + 5)
    (ih : ∀ {n ρ}, ρ .zero = Z → (∀ {u}, Ok b s u → top (ρ u) ≤ 5 * b + 5) → ∀ {x}, Ok b s x → top (F b n ρ x) ≤ 5 * b + 5) :
    ∀ {σ : List Ent} {θ Θ}, (∀ e, e ∈ σ → e.t ≤ 2 ∧ eO b s e) → (∀ p, p ∈ Θ → top p.2 ≤ 5 * b + 5) →
      top (kF b m g θ Θ σ) ≤ 5 * b + 5
  | [], _, _, _, _ => Nat.zero_le _
  | e :: σ, θ, Θ, hσ, hΘ => by
    have ⟨ht, hd, ho⟩ := hσ e List.mem_cons_self
    have hu : Of.uu b m ≤ 5 * b := by unfold Of.uu; omega
    have hD : top (F b (m + 1) (fun u => clo m Θ (g u)) e.d) ≤ 5 * b + 5 := ih
      (by show sadd (cz m Θ (g .zero)) (g .zero) = Z
          rw [hz, sadd_Z]; exact cz_mem.elim id fun ⟨_, _, _, h⟩ => (h.elim nofun nofun))
      (fun hu => by
        refine Nat.le_trans top_sadd (Nat.max_le.2 ⟨?_, hg hu⟩)
        exact cz_mem.elim (fun e => by rw [e]; exact Nat.zero_le _) fun ⟨p, hp, e, _⟩ => e ▸ hΘ p hp) hd
    have hw : ∀ a, e.o = some a → top (wl b m (F b) g Θ a) ≤ 5 * b + 5 := fun a h => by
      refine Nat.le_trans top_sadd (Nat.max_le.2 ⟨?_, ?_⟩)
      · exact zc_mem.elim (fun e => by rw [e]; exact Nat.zero_le _) fun ⟨p, hp, e⟩ => e ▸ hΘ p hp
      · have := ih (n := m + 1) hz hg (ho a h)
        simp only [top]; omega
    have hi : top (it b m (F b) g Θ e) ≤ 5 * b + 5 := by
      unfold it; split <;> rename_i h
      · simp only [top]; omega
      · have := hw _ h
        simp only [top]; omega
    have hn : top (ky b m (F b) g (ap θ (P (Of.uu b m + 3) (it b m (F b) g Θ e) Z)) (nx b m (F b) g θ Θ e) σ) ≤
        5 * b + 5 := top_ky hm hz hg ih (fun e he => hσ e (List.mem_cons_of_mem _ he)) (by
      unfold nx; split <;> rename_i h
      · exact hΘ
      · exact fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hw _ h) (hΘ p))
    show top (P (Of.uu b m + 3) _ _) ≤ _
    simp only [top]; omega

theorem top_F : ∀ s {n ρ}, ρ .zero = Z → (∀ {u}, Ok b s u → top (ρ u) ≤ 5 * b + 5) → ∀ {x}, Ok b s x →
    top (F b n ρ x) ≤ 5 * b + 5
  | 0, _, _, _, _, _, hx => absurd hx.s (Nat.not_le_of_lt (MahloOCF.Tm.size_pos _))
  | s + 1, n, ρ, hz, hρ, x, hx => by
    by_cases hn : lev x ≤ n
    · rw [F_leaf hn]; exact hρ hx
    have hn := Nat.lt_of_not_le hn
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = lev x := ⟨lev x - 1, by omega⟩
    have hmb : m < b := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hm) (Nat.le_trans MahloOCF.lev_hb hx.b)
    have hρ' : ∀ {u}, Ok b s u → top (ρ u) ≤ 5 * b + 5 := fun hu => hρ (hu.mono (Nat.le_succ _))
    have hx' := tl_spec hx (by rintro rfl; cases hm)
    have h1 : top (F b n ρ (tl x)) ≤ 5 * b + 5 := hx'.2.1.elim
      (fun e => by rw [e, F_leaf (Nat.zero_le _), hz]; exact Nat.zero_le _) fun h => top_F s hz hρ' h.1
    have h2 := top_ky (m := m) (g := F b n ρ) (σ := stk (MahloOCF.hd x)) (θ := Z) (Θ := []) hmb
      (by rw [F_leaf (Nat.zero_le _), hz]) (top_F s hz hρ') (fun h1 h2 => top_F s h1 h2)
      (fun e he => ⟨(ents (P := fun _ => True) (n := 0) ⟨trivial, fun _ _ _ => trivial⟩ hx'.1.1 (by rw [MahloOCF.lev_hd]; omega) al_true he).1,
        stk_eO hx'.1.1 he⟩) nofun
    rw [F_hd hz hx.w hm (by omega)]
    simp only [top]; omega

end Of

open T Of
open MahloOCF (Tm Lt WNF lev hb Ok)

/-! ### 体系全体の写像 -/

/-- 新しい ocf-mahlo の可算な項から SideMushroom への写像 -/
def ofMahlo (x : Tm) : T := P 0 (P 0 (P (5 * hb x + 5) (F (hb x) 0 (fun _ => Z) x) Z) Z) Z

theorem gd0 : Gd b s 0 fun _ => Z where
  z := rfl
  nf _ _ := ⟨trivial, trivial⟩
  lt _ hv hl h := absurd (MahloOCF.lev_posY hv.w fun e => MahloOCF.not_lt_zero _ (e ▸ h)) (Nat.not_lt_of_le hl)

/-- 可算な標準形の像は、可算な標準形 -/
theorem ofMahlo_isOT {x : Tm} (hx : WNF x) : isOT (ofMahlo x) :=
  have h : Ok (hb x) x.size x := ⟨hx, Nat.le_refl _, Nat.le_refl _⟩
  (isOT_iff _).2 ⟨isNF_base ((main _ _ gd0).1 h) (top_F _ rfl (fun _ => Nat.zero_le _) h),
    lt_P1 (.inl Nat.zero_lt_one)⟩

/-- 可算な標準形の順序を保つ -/
theorem ofMahlo_lt {x y : Tm} (hx : WNF x) (hy : WNF y) (h0 : Lt y (.Om .zero)) (h : Lt x y) : ofMahlo x < ofMahlo y := by
  refine lt_P1 (lt_P1 ?_)
  obtain h1 | h1 := Nat.lt_or_eq_of_le (hb_mono hx hy h h0)
  · exact .inl (by omega)
  · rw [h1]
    exact lt_P1 ((main _ (max x.size y.size) gd0).2 ⟨hx, Nat.le_of_eq h1, Nat.le_max_left _ _⟩
      ⟨hy, Nat.le_refl _, Nat.le_max_right _ _⟩ h)

end SideMushroom

/-- info: 'SideMushroom.ofMahlo_isOT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.ofMahlo_isOT

/-- info: 'SideMushroom.ofMahlo_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.ofMahlo_lt
