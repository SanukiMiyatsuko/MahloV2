import MahloV2.FS.Sum

/-! 項目の列（`stk`）についての補題 -/

namespace MahloOCF.FS

open Tm

variable {a b c d g l p r u v w x y z B D π : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {e f : Ent} {s s' t q : List Ent}

theorem LLt_irrefl : ∀ {s}, ¬ LLt s s
  | [], h => h
  | _ :: _, h => h.elim eLt_irrefl fun h => LLt_irrefl h.2

theorem not_LLt_app : ∀ {s}, ¬ LLt (s ++ t) s
  | [], h => LLt_nil h
  | _ :: _, h => h.elim eLt_irrefl fun h => not_LLt_app h.2

theorem LLt_app' : ∀ {s}, LLt (s ++ t) (s ++ q) → LLt t q
  | [], h => h
  | _ :: _, h => LLt_app' (h.elim (fun h => (eLt_irrefl h).elim) (·.2))

theorem LLt_app_left : ∀ {s}, LLt t q → LLt (s ++ t) (s ++ q)
  | [], h => h
  | _ :: _, h => .inr ⟨rfl, LLt_app_left h⟩

/-- 同じ階の和でない項の比較は、項目の列の比較 -/
theorem lt_of_stk (hx : WNF x) (hy : WNF y) (px : isPrincipal x = true) (py : isPrincipal y = true) (hl : lev x = lev y)
    (h : LLt (stk x) (stk y)) : Lt x y := by
  obtain k | rfl | k := triY hx hy
  · exact k
  · exact (LLt_irrefl h).elim
  · refine (LLt_irrefl (LLt.trans' (fun e f g he hf hg h h' => h.trans h' (stk_eW hx he) (stk_eW hy hf) (stk_eW hx hg)) h
      (stk_lt hy hx py px hl.symm k))).elim

theorem stk_inj (hx : WNF x) (hy : WNF y) (px : isPrincipal x = true) (py : isPrincipal y = true) (hl : lev x = lev y)
    (h : stk x = stk y) : x = y := by
  obtain k | rfl | k := triY hx hy
  · exact (LLt_irrefl (h ▸ stk_lt hx hy px py hl k)).elim
  · rfl
  · exact (LLt_irrefl (h ▸ stk_lt hy hx py px hl.symm k)).elim

theorem put_sorted : ∀ {s : List Ent}, s.Pairwise (fun f e => dl e f) → (put e s).Pairwise fun f e => dl e f
  | [], _ => List.pairwise_singleton _ _
  | f :: s, h => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [put]
    split
    · exact List.pairwise_cons.2 ⟨fun g hg => (mem_put hg).elim (· ▸ ‹_›) (h1 g ·.1), put_sorted h2⟩
    · exact List.pairwise_singleton _ _

/-- 項目の列は `(t, d)` について狭義に減る -/
theorem stk_sorted : (stk x).Pairwise fun f e => dl e f := by
  induction x using size_induction with
  | h x ih =>
    by_cases h : nb x
    · rw [stk_nb h]; exact put_sorted (ih _ (size_par h))
    · rw [stk_not h]; exact List.Pairwise.nil

theorem sorted_app (h : stk x = s ++ t) (hf : f ∈ s) (he : e ∈ t) : dl e f :=
  (List.pairwise_append.1 (h ▸ stk_sorted (x := x))).2.2 f hf e he

theorem stk_ne (h : nb x) : stk x ≠ [] := by
  rw [stk_nb h]
  obtain ⟨c, h, _⟩ := put_snoc (e := en x) (s := stk (par x))
  rw [h]; exact List.append_ne_nil_of_right_ne_nil _ nofun

/-- 列の最後は `x` の項目 -/
theorem stk_last (h : nb x) : ∃ c, stk x = c ++ [en x] := by
  obtain ⟨c, h', _⟩ := put_snoc (e := en x) (s := stk (par x))
  exact ⟨c, by rw [stk_nb h, h']⟩

/-- 最後の項目より前の部分は、`par x` の列の前の部分 -/
theorem par_pre (h : nb x) (e : stk x = s ++ [en x]) (hs : s ≠ []) : ∃ r, stk (par x) = s ++ r := by
  obtain ⟨c, h1, h2⟩ := put_snoc (e := en x) (s := stk (par x))
  rw [stk_nb h, h1] at e
  obtain rfl := (List.append_inj' e rfl).1
  obtain rfl | ⟨c', f, r, rfl, h4, _⟩ := h2
  · exact (hs rfl).elim
  · exact ⟨r, by rw [h4, List.append_assoc]; rfl⟩

/-- 列の途中までは、`par` でたどれる項の列 -/
theorem In.item (hE : Gd E) (hu : WNF u) (hz : In E u z) (e : stk z = s ++ f :: t) : ∃ y, In E u y ∧ nb y ∧ lev y = lev z ∧
    nm y ≤ nm z ∧ Le y z ∧ stk y = s ++ [f] ∧ f = en y := by
  obtain ⟨y, ⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := stk_pre (Q := fun y => In E u y ∧ lev y = lev z ∧ nm y ≤ nm z ∧ Le y z)
    (fun x ⟨h1, h2, h3, h4⟩ nx h0 =>
      have hp := (par_spec h1.w nx).resolve_left h0
      ⟨h1.par hE hu nx h0, hp.2.2.1.trans h2, Nat.le_trans (nm_par h1.w nx) h3,
        .inr (lt_of_lt_of_leY hp.1 h1.w hz.w hp.2.2.2 h4)⟩) ⟨hz, rfl, Nat.le_refl _, .inl rfl⟩ e
  exact ⟨y, h1, h5, h2, h3, h4, h6, h7⟩

/-- `w` の列を延ばした列を持つ項は `w` 以上で、ノルムも `w` 以上 -/
theorem ext_nm (hE : Gd E) (hu : WNF u) (hz : In E u z) (hw : WNF w) (nw : nb w) (hl : lev w = lev z) (e : stk z = stk w ++ s) :
    nm w ≤ nm z ∧ Le w z ∧ In E u w := by
  obtain ⟨c, h⟩ := stk_last nw
  rw [h, List.append_assoc] at e
  obtain ⟨y, h1, h2, h3, h4, h5, h6, _⟩ := hz.item hE hu e
  obtain rfl := stk_inj hw h1.w nw.prin h2.prin (hl.trans h3.symm) (h.trans h6.symm)
  exact ⟨h4, h5, h1⟩

/-! ### `Ξ_j(D)` と `Ψ_{Ξ_j(D)}(a)` -/

/-- `Ξ_j(D)` か、そこへの崩壊 -/
def Two (j : Nat) (D y : Tm) : Prop := y = .Xi j D ∨ ∃ a, y = .Psi (.Xi j D) a

theorem two_of (hy : WNF y) (ny : nb y) (h : (en y).t = 2) : Two (lev y) (en y).d y := by
  match y, ny with
  | .Om _, _ => cases h
  | .Xi n d, _ => exact .inl rfl
  | .Psi π a, _ =>
    obtain rfl | ⟨c, rfl, _⟩ | ⟨n, d, rfl⟩ := hy.psi_shape
    · cases h
    · cases h
    · exact .inr ⟨a, rfl⟩

theorem Two.spec (h : Two j D y) (hy : WNF y) : WNF D ∧ 1 ≤ j ∧ nm D + 1 ≤ nm y ∧ par y = par (.Xi j D) ∧ IsOF y ∧ lev y = j ∧
    inC D D (.M j) = true ∧ WNF (.Xi j D) := by
  obtain rfl | ⟨a, rfl⟩ := h
  · exact ⟨hy.xi.2.1, hy.xi.1, Nat.le_refl _, rfl, .inl ⟨_, _, rfl⟩, rfl, hy.xi.2.2, hy⟩
  · have h := hy.psi.piF
    exact ⟨h.xi.2.1, h.xi.1, by simp only [nm, isXi, Bool.toNat_true]; omega, rfl, .inr ⟨_, _, _, rfl⟩, rfl, h.xi.2.2, h⟩

/-- `y ∈ C(g, d)` で `y ≥ d` なら引数は `g` 未満 -/
theorem Two.lt (h : Two j D y) (hy : WNF y) (hd : WNF d) (hC : inC y g d = true) (hn : ¬ Lt y d) : Lt D g ∧ inC D g d = true := by
  obtain rfl | ⟨a, rfl⟩ := h
  · have := (inC_xi_iff.1 hC).resolve_left hn; exact ⟨this.2, this.1⟩
  · have h := ((inC_psi_iff.1 hC).resolve_left hn).1
    have := (inC_xi_iff.1 h).resolve_left fun k => hn (transY hy hy.psi.piF hd (lt_psi_targetY hy) k)
    exact ⟨this.2, this.1⟩

theorem Two.inC (h : Two j D y) (hy : WNF y) (hd : WNF d) (hg : WNF g) (hC : inC y g d = true) (hl : Le D g) : inC D g d = true := by
  by_cases hn : Lt y d
  · have ⟨hD, _, _, _, _, _, hD', _⟩ := h.spec hy
    exact inC_of_fr D hD' (fun v hv k => lt_of_lt_of_leY (hD.of_mem_subs hv) hD hg k hl) fun w hw =>
      inC_of_lt hd (wnf_fr hD hw) (transY (wnf_fr hD hw) hy hd (fr_lt hy h w hw) hn)
  · exact (h.lt hy hd hC hn).2

theorem Two.K (h : Two j D y) (hy : WNF y) (hE : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2) (hK : K E y) (hl : ∀ e, e ∈ E → Le D e.1) :
    K E D := fun e he => h.inC hy (hE e he).2 (hE e he).1 (hK e he) (hl e he)

theorem K_xi (h : K E y) (hl : ∀ e, e ∈ E → Lt y e.1) : K E (.Xi j y) := fun e he => inC_xi_iff.2 (.inr ⟨h e he, hl e he⟩)

/-- 列が `w` の列を延ばし、最後が `Ξ` の項目なら、その引数に `w` が見える -/
theorem sees_ext (hw : w = .zero ∨ WNF w ∧ nb w ∧ lev w = j) (hy : WNF y) (ny : nb y) (h : Two j D y)
    (e : stk y = stk w ++ s ++ [en y]) : sees w D = true := by
  obtain rfl | ⟨hw, nw, hl⟩ := hw
  · exact sees_zero
  have ⟨_, _, _, h1, _, h2, _, _⟩ := h.spec hy
  obtain ⟨r, h3⟩ := par_pre ny e fun h => stk_ne nw (List.append_eq_nil_iff.1 h).1
  simp only [sees, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [hl, ← h1]
  intro k
  have h0 : par y ≠ .zero := fun h => by
    rw [h, stk_zero] at h3
    exact stk_ne nw (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h3.symm).1).1
  have hp := (par_spec hy ny).resolve_left h0
  have := stk_lt hp.1 hw hp.2.1 nw.prin (hp.2.2.1.trans (h2.trans hl.symm)) k
  rw [h3, List.append_assoc] at this
  exact not_LLt_app this

/-! ### `up` -/

theorem up_nb {P : Tm → Bool} (h : nb x) : up P x = if P x then x else up P (par x) := by rw [up, dite_eq_left h]
theorem up_not {P : Tm → Bool} (h : ¬ nb x) : up P x = .zero := by rw [up, dite_eq_right h]

theorem up_spec {P : Tm → Bool} {Q : Tm → Prop} (hQ : ∀ x, Q x → nb x → par x ≠ .zero → Q (par x)) : ∀ {x}, Q x →
    up P x = .zero ∨ P (up P x) = true ∧ nb (up P x) ∧ Q (up P x) := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro h
    by_cases nx : nb x
    · rw [up_nb nx]
      split
      · exact .inr ⟨‹_›, nx, h⟩
      · by_cases h0 : par x = .zero
        · rw [h0, up_not id]; exact .inl rfl
        · exact ih _ (size_par nx) (hQ x h nx h0)
    · exact .inl (up_not nx)

theorem put_ge {b : Tm} : ∀ {s t : List Ent}, (∀ f, f ∈ s → ¬ dl f ⟨2, b, none⟩) → (∀ f, f ∈ s → WNF f.d) → WNF e.d → WNF b →
    dl e ⟨2, b, none⟩ → put e (s ++ t) = s ++ put e t
  | [], _, _, _, _, _, _ => rfl
  | f :: s, t, h, h', he, hb, hd => by
    have h1 := h f List.mem_cons_self
    have h2 : dl e f := by
      have hf := h' f List.mem_cons_self
      obtain k | ⟨k, k'⟩ := hd
      · refine .inl (Nat.lt_of_lt_of_le k (Nat.le_of_not_lt fun k => h1 (.inl k)))
      · obtain h3 | h3 := Nat.lt_or_ge 2 f.t
        · exact .inl (k ▸ h3)
        · have h4 : f.t = 2 := Nat.le_antisymm h3 (Nat.le_of_not_lt fun k => h1 (.inl k))
          exact .inr ⟨k.trans h4.symm, lt_of_lt_of_leY he hb hf k' (le_of_not_ltY hf hb fun k => h1 (.inr ⟨h4, k⟩))⟩
    rw [List.cons_append, put, ite_eq_left h2, put_ge (fun f hf => h f (List.mem_cons_of_mem _ hf))
      (fun f hf => h' f (List.mem_cons_of_mem _ hf)) he hb hd]; rfl

/-- `up (ge j b) x` の列は、`x` の列のうち引数が `b` 以上の `Ξ` の項目からなる前の部分 -/
theorem ge_iff : ge j b x = true ↔ (lev x = j ∧ (en x).t = 2) ∧ ¬ Lt (en x).d b := by
  have e {a b : Nat} : (a == b) = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
  simp only [ge, Bool.and_eq_true, e, Bool.not_eq_true', decide_eq_false_iff_not]

theorem up_ge (hb : WNF b) : ∀ {x}, WNF x → (nb x → lev x = j) → ∃ s, stk x = stk (up (ge j b) x) ++ s ∧
    (∀ f, f ∈ stk (up (ge j b) x) → ¬ dl f ⟨2, b, none⟩) ∧ ∀ f, f ∈ s → dl f ⟨2, b, none⟩ := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro hx hl
    by_cases nx : nb x
    · rw [up_nb nx]
      split <;> rename_i h
      · refine ⟨[], (List.append_nil _).symm, fun f hf k => ?_, nofun⟩
        rw [ge_iff] at h
        obtain ⟨c, h1⟩ := stk_last nx
        have h2 : f = en x ∨ dl (en x) f := by
          rw [h1] at hf
          refine (List.mem_append.1 hf).symm.imp List.mem_singleton.1 fun hf => sorted_app h1 hf List.mem_cons_self
        obtain rfl | h2 := h2
        · obtain k | k := k
          · rw [h.1.2] at k; exact Nat.lt_irrefl _ k
          · exact h.2 k.2
        · obtain k | k := h2.trans k (wnf_en hx nx).1 (stk_eW hx hf).1 hb
          · rw [h.1.2] at k; exact Nat.lt_irrefl _ k
          · exact h.2 k.2
      · have hp : WNF (par x) := (par_spec hx nx).elim (fun h => h ▸ WNF.zero) (·.1)
        obtain ⟨s, h1, h2, h3⟩ := ih _ (size_par nx) hp fun n => ((par_spec hx nx).resolve_left n.ne).2.2.1.trans (hl nx)
        have hd : dl (en x) ⟨2, b, none⟩ := by
          rw [ge_iff] at h
          have ht : (en x).t ≤ 2 := by cases x with
            | Psi π _ => cases π <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
            | _ => simp [en]
          obtain ht | ht := Nat.lt_or_eq_of_le ht
          · exact .inl ht
          · exact .inr ⟨ht, Decidable.byContradiction fun k => h ⟨⟨hl nx, ht⟩, k⟩⟩
        have hup : WNF (up (ge j b) (par x)) := (up_spec (Q := WNF) (fun _ h n h0 => ((par_spec h n).resolve_left h0).1) hp).elim
          (fun h => h ▸ WNF.zero) (·.2.2)
        refine ⟨put (en x) s, ?_, h2, fun f hf => (mem_put hf).elim (· ▸ hd) (h3 f ·.1)⟩
        rw [stk_nb nx, h1, put_ge h2 (fun f hf => (stk_eW hup hf).1) (wnf_en hx nx).1 hb hd]
    · rw [up_not nx, stk_not nx, stk_zero]
      exact ⟨[], rfl, nofun, nofun⟩

end MahloOCF.FS
