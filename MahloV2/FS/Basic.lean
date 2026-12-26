import MahloV2.FS.Defs

/-! ノルム・和・条件 `E` についての補題 -/

namespace MahloOCF.FS

open Tm

variable {a b c d e g l p r u v w x y z B D π : Tm} {i j k n m : Nat} {E : List (Tm × Tm)}

/-! ### ノルム -/

theorem nm_subs : ∀ {x w}, w ∈ subs x → nm w ≤ nm x
  | .plus a b, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp nm_subs nm_subs; simp only [nm]; omega
  | .Om a, w, h | .Xi _ a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := nm_subs h; simp only [nm]; omega
  | .Psi π a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp nm_subs nm_subs; simp only [nm]; omega
  | .zero, w, h | .M _, w, h => by rw [List.mem_singleton.1 h]; exact Nat.le_refl _

theorem nm_pos (hx : WNF x) (h : x ≠ .zero) : 1 ≤ nm x := by
  cases x <;> simp only [nm] <;> first | exact absurd rfl h | omega

/-- 和でない `x` の中に見える節点のノルムは `x` より小さい -/
theorem nm_fr {R : Tm} (hx : WNF x) (px : isPrincipal x = true) (hw : w ∈ fr R x) (hR : ¬ Lt x R) : nm w + 1 ≤ nm x := by
  cases x with
  | zero | plus => cases px
  | M => cases hw
  | Om a => exact Nat.succ_le_succ (nm_subs (fr_spec (x := a) hw).1)
  | Xi n a =>
    rw [fr, ite_eq_right hR] at hw
    exact Nat.succ_le_succ (nm_subs (fr_spec hw).1)
  | Psi π a =>
    rw [fr, ite_eq_right hR] at hw
    obtain hw | hw := List.mem_append.1 hw
    · obtain rfl | ⟨c, rfl, _⟩ | ⟨n, d, rfl⟩ := hx.psi_shape
      · cases hw
      · have := nm_subs (fr_spec (x := c) hw).1; simp only [nm]; omega
      · have := nm_subs (fr_spec hw).1; simp only [nm, isXi, Bool.toNat_true] at *; omega
    · have := nm_subs (fr_spec hw).1; simp only [nm]; omega

theorem nm_hd : nm (hd x) ≤ nm x := by cases x <;> simp only [hd, nm] <;> omega

theorem nm_predT : ∀ {c}, WNF c → isSucc c = true → nm (predT c) ≤ nm c
  | .plus a b, h, hs => by
    have hb := h.plus.2.2.2
    rw [predT_plus hb]
    split
    · simp only [nm]; omega
    · have := nm_predT h.plus.2.1 (isSucc_plus hb ▸ hs); simp only [nm]; omega
  | .Psi π a, h, hs => by
    have e : Tm.Psi π a = one := by simpa [isSucc, summands] using hs
    cases e; exact Nat.zero_le _

theorem nm_omOf : nm (omOf c) ≤ nm c + 1 := by unfold omOf; split; exact Nat.le_succ _; exact Nat.le_refl _
theorem nm_le_omOf : nm c ≤ nm (omOf c) := by unfold omOf; split; exact Nat.le_refl _; exact Nat.le_succ _

theorem nm_par (hx : WNF x) (h : nb x) : nm (par x) ≤ nm x := by
  have hm {n d} : nm (mx n (fr (.M n) d)) ≤ nm d :=
    mx_mem.elim (fun h => h ▸ Nat.zero_le _) fun h => nm_subs (fr_spec h.1).1
  match x, h with
  | .Om ζ, _ => exact Nat.le_succ_of_le nm_hd
  | .Xi n d, _ => exact Nat.le_succ_of_le hm
  | .Psi π a, _ =>
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩ := hx.psi_shape
    · exact Nat.zero_le _
    · rw [par, ite_eq_left hs]
      have := nm_predT hx.psi.piF.om.1 hs
      have := nm_omOf (c := predT c)
      simp only [nm]; omega
    · have := hm (n := n) (d := d)
      simp only [par, nm]; omega

theorem nm_succT (hx : WNF x) : nm (succT x) ≤ nm x + 1 := by
  induction x with
  | zero => exact Nat.le_refl _
  | plus a b _ ih => have := ih hx.plus.2.1; simp only [succT, nm]; omega
  | _ => simp only [succT, nm, one, isXi, Bool.toNat_false]; omega

/-! ### 先頭の加数 -/

theorem hd_prin (h : isPrincipal x = true) : hd x = x := by cases x <;> first | rfl | cases h

theorem hd_le (h : WNF x) : Le (hd x) x := by
  cases x <;> first | exact .inr (lt_plus_leftY h) | exact .inl rfl

theorem hd_lt' (h : WNF x) (hy : isPrincipal y = true) : Lt (hd x) y ↔ Lt x y := by
  by_cases h0 : x = .zero
  · subst h0; exact .rfl
  · exact hd_lt h hy h0

theorem plus_hd (h : WNF (.plus a b)) : Le (hd b) a := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  refine le_of_ne_gtY (wnf_hd hb) ha ?_
  cases b <;> first | exact h.plus_head rfl | exact (h0 rfl).elim

theorem mk_plus (ha : WNF a) (hb : WNF b) (hp : isPrincipal a = true) (h0 : b ≠ .zero) (h : Le (hd b) a) : WNF (.plus a b) :=
  .mk_plus ha hb hp h0 fun s r e => by
    have : s = hd b := by cases b <;> cases e <;> rfl
    exact this ▸ ne_gt_of_le h

theorem not_prin (h : isPrincipal x = false) : x = .zero ∨ ∃ a b, x = .plus a b := by
  cases x <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩ | cases h

/-- `a` 以上 `a + b` 未満の項 -/
theorem btw (h : WNF (.plus a b)) (hv : WNF v) (h1 : Lt v (.plus a b)) (h2 : ¬ Lt v a) :
    v = a ∨ ∃ v', v = .plus a v' ∧ Lt v' b := by
  have ⟨ha, hb, hp, h0⟩ := h.plus
  cases e : isPrincipal v with
  | true => exact .inl (((lt_prin_plus_iffY hv e h).1 h1).resolve_right h2)
  | false =>
    obtain rfl | ⟨a', b', rfl⟩ := not_prin e
    · exact (h2 (zero_lt (by rintro rfl; cases hp))).elim
    · by_cases k : a' = a
      · subst k; exact .inr ⟨b', rfl, lt_plus_plus_same.1 h1⟩
      · exact (h2 ((lt_plus_prin_iffY hv hp).2 ((lt_plus_plus_neY hv h k).1 h1))).elim

/-! ### 条件 `E` -/

/-- `z ∈ C(g, d)`（`(g, d) ∈ E`） -/
def K (E : List (Tm × Tm)) (z : Tm) : Prop := ∀ e, e ∈ E → inC z e.1 e.2 = true

/-- 条件 `E` を満たす `u` 未満の標準形 -/
structure In (E : List (Tm × Tm)) (u z : Tm) : Prop where
  w : WNF z
  lt : Lt z u
  k : K E z

theorem K_plus : K E (.plus a b) ↔ K E a ∧ K E b :=
  ⟨fun h => ⟨fun e he => by have := h e he; rw [inC_plus, Bool.and_eq_true] at this; exact this.1,
    fun e he => by have := h e he; rw [inC_plus, Bool.and_eq_true] at this; exact this.2⟩,
    fun h e he => by rw [inC_plus, Bool.and_eq_true]; exact ⟨h.1 e he, h.2 e he⟩⟩

theorem K_zero : K E .zero := fun _ _ => inC_zero _ _
theorem K_M : K E (.M n) := fun _ _ => inC_M _ _ _
theorem K_om : K E (.Om a) ↔ K E a := forall_congr' fun _ => by rw [inC_om]
theorem K_omOf : K E (omOf a) ↔ K E a := by unfold omOf; split; exact .rfl; exact K_om
theorem K_cons {e : Tm × Tm} : K (e :: E) z ↔ inC z e.1 e.2 = true ∧ K E z := List.forall_mem_cons

theorem K_hd (h : K E x) : K E (hd x) := by cases x <;> first | exact (K_plus.1 h).1 | exact h

theorem K_pred (hc : WNF c) (hs : isSucc c = true) (h : K E c) : K E (predT c) := fun e he => inC_pred hc hs (h e he)

/-- 条件の列が満たすこと：`d` は増え、`g` は減る -/
inductive Gd : List (Tm × Tm) → Prop
  | nil : Gd []
  | cons {g d : Tm} {E : List (Tm × Tm)} : Gd E → WNF g → WNF d → inC g g d = true → K E g → K E d → (∀ e, e ∈ E → Lt e.2 d ∧ Le g e.1) →
      ((∃ π, d = .Psi π g) ∨ (∃ j B, d = .Xi j B ∧ Le g B) ∨ ∃ j, d = .M j) → (E = [] → Lt d (.Om .zero)) → Gd ((g, d) :: E)

theorem Gd.wnf (h : Gd E) : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2 := by
  induction h with
  | nil => nofun
  | cons _ h1 h2 _ _ _ _ _ _ ih => exact List.forall_mem_cons.2 ⟨⟨h1, h2⟩, ih⟩

theorem Gd.top (h : Gd ((g, d) :: E)) : ∀ e, e ∈ (g, d) :: E → Le g e.1 ∧ Le e.2 d ∧ inC g e.1 e.2 = true := by
  cases h with
  | cons _ _ _ h3 h4 _ h6 => exact List.forall_mem_cons.2 ⟨⟨.inl rfl, .inl rfl, h3⟩, fun e he => ⟨(h6 e he).2, .inr (h6 e he).1, h4 e he⟩⟩

theorem Gd.K_top (h : Gd ((g, d) :: E)) : K ((g, d) :: E) g := fun e he => (h.top e he).2.2

theorem In.par (h : In E u x) (hE : Gd E) (hu : WNF u) (nx : nb x) (h0 : par x ≠ .zero) : In E u (par x) :=
  have hp := (par_spec h.w nx).resolve_left h0
  ⟨hp.1, transY hp.1 h.w hu hp.2.2.2 h.lt, fun e he => inC_par (hE.wnf e he).2 h.w nx (h.k e he) h0⟩

theorem In.hd (h : In E u x) (hu : isPrincipal u = true) : In E u (hd x) := ⟨wnf_hd h.w, (hd_lt' h.w hu).2 h.lt, K_hd h.k⟩

/-- 引数の上限を下げる：見える引数のうち `g` 未満のものが `g'` 未満なら `C(g, d) ⊆ C(g', d)` -/
theorem self_inC {g g' N0 S0} (hE : ∀ e, e ∈ E → WNF e.2 ∧ Lt e.2 d) (hd : WNF d)
    (H : ∀ v, WNF v → K ((g, d) :: E) v → Lt v g → nm v < N0 → v.size < S0 → Lt v g') :
    ∀ {x}, WNF x → K ((g, d) :: E) x → nm x ≤ N0 → x.size ≤ S0 → inC x g' d = true := by
  have up {t v : Tm} (ht : WNF t) (h : K ((g, d) :: E) t) (hn : ¬ Lt t d)
      (h' : ∀ e : Tm × Tm, inC t e.1 e.2 = true → ¬ Lt t e.2 → inC v e.1 e.2 = true) : K ((g, d) :: E) v :=
    fun e he => h' e (h e he) fun k => hn (by
      obtain rfl | he := List.mem_cons.1 he
      · exact k
      · exact transY ht (hE e he).1 hd k (hE e he).2)
  intro x
  induction x with
  | zero => intros; exact inC_zero _ _
  | M => intros; exact inC_M _ _ _
  | plus a b iha ihb =>
    intro hx h h1 h2
    simp only [nm, Tm.size] at h1 h2
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨iha hx.plus.1 (K_plus.1 h).1 (by omega) (by omega), ihb hx.plus.2.1 (K_plus.1 h).2 (by omega) (by omega)⟩
  | Om a ih =>
    intro hx h h1 h2
    simp only [nm, Tm.size] at h1 h2
    rw [inC_om]
    exact ih hx.om.1 (K_om.1 h) (by omega) (by omega)
  | Xi m a ih =>
    intro hx h h1 h2
    simp only [nm, Tm.size] at h1 h2
    by_cases k : Lt (.Xi m a) d
    · exact inC_xi_iff.2 (.inl k)
    · have ha := up hx h k fun e he k => ((inC_xi_iff.1 he).resolve_left k).1
      exact inC_xi_iff.2 (.inr ⟨ih hx.xi.2.1 ha (by omega) (by omega), H a hx.xi.2.1 ha
        ((inC_xi_iff.1 (h _ List.mem_cons_self)).resolve_left k).2 (by omega) (by omega)⟩)
  | Psi π a ih ih' =>
    intro hx h h1 h2
    simp only [nm, Tm.size] at h1 h2
    by_cases k : Lt (.Psi π a) d
    · exact inC_psi_iff.2 (.inl k)
    · have hp := up hx h k fun e he k => ((inC_psi_iff.1 he).resolve_left k).1
      have ha := up hx h k fun e he k => ((inC_psi_iff.1 he).resolve_left k).2.1
      exact inC_psi_iff.2 (.inr ⟨ih hx.psi.piF hp (by omega) (by omega), ih' hx.psi.aF ha (by omega) (by omega), H a hx.psi.aF ha
        ((inC_psi_iff.1 (h _ List.mem_cons_self)).resolve_left k).2.2 (by omega) (by omega)⟩)

theorem mono_g {g' : Tm} (hx : WNF x) (hg : WNF g) (hg' : WNF g') (h : inC x g d = true) (h' : Le g g') : inC x g' d = true :=
  inC_mono x g d g' d h (fun _ _ k => k) fun _ hv k => lt_of_lt_of_leY (hx.of_mem_subs hv) hg hg' k h'

/-! ### `par`（`Ξ_j(D)` を作るときに見える最大の節点）と `sees` -/

theorem mem_par (h : par (.Xi j D) ≠ .zero) : par (.Xi j D) ∈ fr (.M j) D ∧ lev (par (.Xi j D)) = j :=
  mx_mem.resolve_left h

theorem le_par (hD : WNF D) (hl : l ∈ fr (.M j) D) (h : lev l = j) : Le l (par (.Xi j D)) :=
  le_mx (fun _ => wnf_fr hD) hl h

theorem sees_iff (hD : WNF D) (hw : WNF w) (h0 : w ≠ .zero) :
    sees w D = true ↔ ∃ l, l ∈ fr (.M (lev w)) D ∧ lev l = lev w ∧ ¬ Lt l w := by
  simp only [sees, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    have := mem_par (j := lev w) fun e => h (e ▸ zero_lt h0)
    exact ⟨_, this.1, this.2, h⟩
  · rintro ⟨l, h1, h2, h3⟩ h4
    have h5 := le_par hD h1 h2
    exact h3 (lt_of_le_of_ltY (wnf_fr hD h1) (wnf_mx hD) hw h5 h4)

theorem sees_zero : sees .zero D = true := by
  simp only [sees, Bool.not_eq_true', decide_eq_false_iff_not]; exact not_lt_zero _

theorem sees_plus (h : WNF (.plus a b)) (hw : WNF w) : sees w (.plus a b) = true ↔ sees w a = true ∨ sees w b = true := by
  by_cases h0 : w = .zero
  · subst h0; simp only [sees_zero, true_or]
  rw [sees_iff h hw h0, sees_iff h.plus.1 hw h0, sees_iff h.plus.2.1 hw h0]
  constructor
  · rintro ⟨l, h1, h2⟩
    exact (List.mem_append.1 h1).imp (⟨l, ·, h2⟩) (⟨l, ·, h2⟩)
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩)
    · exact ⟨l, fr_mem_plus_l h1, h2⟩
    · exact ⟨l, fr_mem_plus_r h1, h2⟩

/-- 見える `w` は、見ている項以下 -/
theorem sees_le (hD : WNF D) (hw : WNF w) (h : sees w D = true) : ¬ Lt D w := by
  by_cases h0 : w = .zero
  · subst h0; exact not_lt_zero _
  obtain ⟨l, h1, h2, h3⟩ := (sees_iff hD hw h0).1 h
  have hl := wnf_fr hD h1
  exact fun k => h3 (lt_of_le_of_ltY hl hD hw (fr_leY (.M' (lev_posY hw h0)) hD h1) k)

theorem sees_self (hw : WNF w) (h : IsOF w) : sees w w = true := by
  refine (sees_iff hw hw h.ne_zero).2 ⟨w, ?_, rfl, Lt.irrefl _⟩
  have := (lt_M_iffY hw (h.lev_pos hw)).2 (Nat.le_refl _)
  obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h
  · exact fr_mem_xi_self this
  · exact fr_mem_psi_self this

/-! ### `cut` -/

theorem cut_prin (h : isPrincipal b = true) : cut w b = if Lt w b then b else .zero := by
  cases b <;> first | rfl | cases h

/-- 数学的帰納法のための `cut` の三つの形 -/
theorem cut_ind {P : Tm → Tm → Prop} (h0 : P .zero .zero) (h1 : ∀ b, isPrincipal b = true → WNF b → Lt w b → P b b)
    (h2 : ∀ b, isPrincipal b = true → WNF b → ¬ Lt w b → P b .zero)
    (h3 : ∀ a b, WNF (.plus a b) → sees w a = true → P (.plus a b) (.plus a b))
    (h4 : ∀ a b, WNF (.plus a b) → sees w a = false → P b (cut w b) → cut w b ≠ .zero → P (.plus a b) (.plus a (cut w b)))
    (h5 : ∀ a b, WNF (.plus a b) → sees w a = false → P b .zero → cut w b = .zero → Lt w a → P (.plus a b) a)
    (h6 : ∀ a b, WNF (.plus a b) → sees w a = false → P b .zero → cut w b = .zero → ¬ Lt w a → P (.plus a b) .zero) :
    ∀ {b}, WNF b → P b (cut w b) := by
  intro b hb
  induction b with
  | zero => exact h0
  | plus a b _ ih =>
    have ih := ih hb.plus.2.1
    rw [cut]
    split
    · exact h3 a b hb ‹_›
    · have hs : sees w a = false := (Bool.not_eq_true _).mp ‹_›
      split
      · rename_i e
        rw [e] at ih
        split
        · exact h5 a b hb hs ih e ‹_›
        · exact h6 a b hb hs ih e ‹_›
      · exact h4 a b hb hs ih ‹_›
  | _ =>
    rw [cut_prin rfl]
    split
    · exact h1 _ rfl hb ‹_›
    · exact h2 _ rfl hb ‹_›

theorem cut_spec (hb : WNF b) : WNF (cut w b) ∧ Le (cut w b) b ∧ Le (hd (cut w b)) (hd b) ∧
    ∀ v, WNF v → Lt v b → ¬ Lt v (cut w b) → (cut w b).size ≤ v.size := by
  refine cut_ind (P := fun b c => WNF c ∧ Le c b ∧ Le (hd c) (hd b) ∧ ∀ v, WNF v → Lt v b → ¬ Lt v c → c.size ≤ v.size)
    ⟨.zero, .inl rfl, .inl rfl, fun _ _ _ _ => size_pos _⟩ (fun b _ h _ => ⟨h, .inl rfl, .inl rfl, fun _ _ h h' => (h' h).elim⟩)
    (fun b p h _ => ⟨.zero, .inr (zero_lt fun e => by subst e; cases p), (hd_prin p).symm ▸ .inr (zero_lt fun e => by subst e; cases p),
      fun _ _ _ _ => size_pos _⟩)
    (fun a b h _ => ⟨h, .inl rfl, .inl rfl, fun _ _ h h' => (h' h).elim⟩) ?_ ?_ ?_ hb
  · intro a b h _ ⟨h1, h2, h3, h4⟩ h0
    have ⟨ha, hb, hp, _⟩ := h.plus
    have h5 : WNF (.plus a (cut w b)) := mk_plus ha h1 hp h0 (le_transY (wnf_hd h1) (wnf_hd hb) ha h3 (plus_hd h))
    refine ⟨h5, h2.imp (congrArg _) lt_plus_plus_same.2, .inl rfl, fun v hv k k' => ?_⟩
    have ha' : ¬ Lt v a := fun k => k' (transY hv ha h5 k (lt_plus_leftY h5))
    obtain rfl | ⟨v', rfl, h6⟩ := btw h hv k ha'
    · exact (k' (lt_plus_leftY h5)).elim
    · have := h4 v' hv.plus.2.1 h6 fun k => k' (lt_plus_plus_same.2 k)
      simp only [Tm.size]; omega
  · intro a b h _ _ _ _
    have ⟨ha, hb, hp, _⟩ := h.plus
    refine ⟨ha, .inr (lt_plus_leftY h), by rw [hd_prin hp]; exact .inl rfl, fun v hv k k' => ?_⟩
    obtain rfl | ⟨v', rfl, _⟩ := btw h hv k k'
    · exact Nat.le_refl _
    · simp only [Tm.size]; omega
  · intro a b h _ _ _ _
    exact ⟨.zero, .inr (zero_lt nofun), .inr (zero_lt fun e => by have := h.plus.2.2.1; rw [show a = .zero from e] at this; cases this),
      fun _ _ _ _ => size_pos _⟩

theorem cut_K (hb : WNF b) : K E b → K E (cut w b) :=
  cut_ind (P := fun b c => K E b → K E c) id (fun _ _ _ _ => id) (fun _ _ _ _ _ => K_zero) (fun _ _ _ _ => id)
    (fun _ _ _ _ h _ k => K_plus.2 ⟨(K_plus.1 k).1, h (K_plus.1 k).2⟩) (fun _ _ _ _ _ _ _ k => (K_plus.1 k).1)
    (fun _ _ _ _ _ _ _ _ => K_zero) hb

/-- `w` が見える `b` 未満の項は `cut w b` 未満 -/
theorem lt_cut (hw : WNF w) (hb : WNF b) : ∀ {D}, WNF D → Lt D b → sees w D = true → Lt D (cut w b) := by
  refine cut_ind (P := fun b c => ∀ {D}, WNF D → Lt D b → sees w D = true → Lt D c) (fun _ h _ => (not_lt_zero _ h).elim)
    (fun _ _ _ _ _ _ h _ => h) (fun b _ hb k D hD h h' => ?_) (fun _ _ _ _ _ _ h _ => h) ?_ ?_ ?_ hb
  · exact (sees_le hD hw h' (lt_of_lt_of_leY hD hb hw h (le_of_not_ltY hw hb k))).elim
  · intro a b h hs ih h0 D hD k k'
    have h5 := cut_spec (w := w) h.plus.2.1
    have h5 : WNF (.plus a (cut w b)) := mk_plus h.plus.1 h5.1 h.plus.2.2.1 h0 (le_transY (wnf_hd h5.1) (wnf_hd h.plus.2.1) h.plus.1 h5.2.2.1 (plus_hd h))
    by_cases ha : Lt D a
    · exact transY hD h.plus.1 h5 ha (lt_plus_leftY h5)
    obtain rfl | ⟨D', rfl, h6⟩ := btw h hD k ha
    · exact lt_plus_leftY h5
    · refine lt_plus_plus_same.2 (ih hD.plus.2.1 h6 (((sees_plus hD hw).1 k').resolve_left ?_))
      rw [hs]; nofun
  · intro a b h hs ih _ _ D hD k k'
    refine Decidable.byContradiction fun ha => ?_
    obtain rfl | ⟨D', rfl, h6⟩ := btw h hD k ha
    · rw [hs] at k'; cases k'
    · exact not_lt_zero _ (ih hD.plus.2.1 h6 (((sees_plus hD hw).1 k').resolve_left (by rw [hs]; nofun)))
  · intro a b h hs ih _ ha' D hD k k'
    by_cases ha : Lt D a
    · exact (sees_le hD hw k' (lt_of_lt_of_leY hD h.plus.1 hw ha (le_of_not_ltY hw h.plus.1 ha'))).elim
    obtain rfl | ⟨D', rfl, h6⟩ := btw h hD k ha
    · rw [hs] at k'; cases k'
    · exact (not_lt_zero _ (ih hD.plus.2.1 h6 (((sees_plus hD hw).1 k').resolve_left (by rw [hs]; nofun)))).elim

/-- 最後の加数が `w` より大きいか、手前の加数に `w` が見える -/
def okc (w : Tm) : Tm → Prop
  | .zero => False
  | .plus a b => sees w a = true ∨ okc w b
  | b => Lt w b

theorem okc_prin (h : isPrincipal b = true) : okc w b ↔ Lt w b := by cases b <;> first | exact .rfl | cases h

theorem cut_okc (hb : WNF b) : cut w b ≠ .zero → okc w (cut w b) :=
  cut_ind (P := fun _ c => c ≠ .zero → okc w c) (fun h => (h rfl).elim) (fun _ p _ h _ => (okc_prin p).2 h)
    (fun _ _ _ _ h => (h rfl).elim) (fun _ _ _ h _ => .inl h) (fun _ _ _ _ h h0 _ => .inr (h h0))
    (fun _ _ h _ _ _ h' _ => (okc_prin h.plus.2.2.1).2 h') (fun _ _ _ _ _ _ _ h => (h rfl).elim) hb

end MahloOCF.FS
