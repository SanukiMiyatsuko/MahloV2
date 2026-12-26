import MahloV2.FS.Bel

/-! `Ψ_u(x)` が標準形になること -/

namespace MahloOCF.FS

open Tm

variable {a b c d g l p r u v w x y z B D π : Tm} {i j k n m N : Nat} {E : List (Tm × Tm)}

/-- `y ∈ C(g, d)` は、引数の中に見える節点に受け継がれる -/
theorem two_leaf (h : Two j D y) (hy : WNF y) (hd : WNF d) (hC : inC y g d = true) (hl : l ∈ fr (.M j) D) : inC l g d = true := by
  have ⟨hD, hj, _, _, _, hl', _, _⟩ := h.spec hy
  by_cases k : Lt y d
  · exact inC_of_lt hd (wnf_fr hD hl) (transY (wnf_fr hD hl) hy hd (fr_lt hy h l hl) k)
  · refine fr_of_inC D (fun v hv h1 h2 => h1 ((lt_M_iffY (hD.of_mem_subs hv) hj).2 ?_)) (h.lt hy hd hC k).2 l hl
    have := lev_le_of_lt_gen h2
    have : ¬ lev y < lev d := fun h => k (lt_of_lev_lt' h)
    omega

/-- まだ標準形とは分からない `Ψ_u(x)` との比較：`u` 未満の `w` は、中に見える `Ψ_u(a)` の `a` がすべて `x` 未満なら
`Ψ_u(x)` 未満 -/
theorem lt_new (hE : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2) (hu : WNF u) (ht : IsTgt u)
    (H : ∀ a, WNF (.Psi u a) → K E (.Psi u a) → nm (.Psi u a) ≤ N → Lt a x) :
    ∀ {w}, WNF w → K E w → nm w ≤ N → Lt w u → Lt w (.Psi u x) := by
  have pu : isPrincipal u = true := by obtain rfl | ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ := ht <;> rfl
  intro w
  induction w using size_induction with
  | h w ih =>
  intro hw hk hn h
  by_cases hl : lev w < lev u
  · exact lt_of_lev_lt' hl
  have hl : lev w = lev u := Nat.le_antisymm (lev_le_of_lt_gen h) (Nat.le_of_not_lt hl)
  have hb {n b} (h2 : Two n b w) (hn' : n = lev u) : baseOf (.Xi n b) (.Psi u x) = true := by
    have ⟨h3, h4, h5, _, _, _, h6, _⟩ := h2.spec hw
    refine (baseOf_xi_iff _ _ _).2 ⟨?_, inC_of_fr b h6 (fun _ _ k => k) fun l hl => inC_of_lt_node (fr_node hl) ?_⟩
    · rw [kTerm]; split
      · exact zero_lt nofun
      · exact (lt_principal_iff rfl rfl).2 (cmpP_M_psi (by omega)).1
    · have h7 := (fr_spec hl).1
      have h8 := size_le_of_mem_subs h7
      have h9 := nm_subs h7
      refine ih l (Nat.lt_of_le_of_lt h8 ?_) (wnf_fr h3 hl) (fun e he => two_leaf h2 hw (hE e he).2 (hk e he) hl) (by omega)
        (transY (wnf_fr h3 hl) hw hu (fr_lt hw h2 l hl) h)
      obtain rfl | ⟨a, rfl⟩ := h2 <;> simp only [Tm.size] <;> omega
  cases w with
  | zero => exact zero_lt nofun
  | M m => exact (lt_principal_iff rfl rfl).2 (cmpP_M_psi hl).1
  | plus a b =>
    exact (lt_plus_prin_iffY hw rfl).2 (ih a (by simp only [Tm.size]; omega) hw.plus.1 (K_plus.1 hk).1
      (by simp only [nm] at hn; omega) ((lt_plus_prin_iffY hw pu).1 h))
  | Om a =>
    have ho (c : Tm) (e : u = .Om c) : Lt (.Om a) (.Psi u x) := by subst e; exact lt_om_psiOmG.2 (lt_om_iffG.1 h)
    obtain h1 | ⟨c, h1, _⟩ | ⟨n, p, rfl⟩ := ht
    · exact ho _ h1
    · exact ho _ h1
    · have := ih a (Nat.lt_succ_self _) hw.om.1 (K_om.1 hk) (Nat.le_of_succ_le hn) ((lt_om_OFG (.inl ⟨_, _, rfl⟩) hu).1 h)
      exact (lt_principal_iff rfl rfl).2 ((cmpP_om_OF (.inr ⟨_, _, _, rfl⟩) hl).trans this)
  | Xi n b =>
    refine (lt_xi_psiY (n := n) hl.symm).2 fun k => ?_
    rw [lt_psi_xiY (n := n) hl.symm, swapY hw hu, h, hb (.inl rfl) hl] at k
    exact k.elim (· rfl) nofun
  | Psi π a =>
    by_cases e : π = u
    · subst e; exact lt_psi_psi_same.2 (H a hw hk hn)
    refine (lt_psi_psiY (π := π) (σ := u) hl).2 (.inr ?_)
    have hπ := hw.psi.piF
    by_cases k : Lt u π
    · refine .inl ⟨e, k, ?_⟩
      have ho (c : Tm) (e' : u = .Om c) (hc : c = .zero ∨ isSucc c = true) : baseOf u (.Psi π a) = false := by
        subst e'
        have hc' := hu.om.1
        have h1 (hO : IsOF (.Psi π a)) : baseOf (.Om c) (.Psi π a) = false := by
          have h2 := (lt_OF_omY hO hw hc').1 h
          obtain rfl | hs := hc
          · exact (not_lt_zero _ h2).elim
          · exact Bool.eq_false_iff.2 fun h3 => lt_pred_absurd hc' hs hw h2
              ((omOf_lt (predT_WNF hc' hs) hw ((baseOf_om_succ hs).1 h3)).1 hO)
        have h2 (c' : Tm) (e : π = .Om c') : False := by
          subst e
          exact not_lt_of_leY hπ.om.1 hc' ((lt_psiOm_omY hw hc').1 h) (lt_om_iffG.1 k)
        obtain h3 | ⟨_, h3, _⟩ | ⟨_, _, h3⟩ := hw.psi_shape
        · exact (h2 _ h3).elim
        · exact (h2 _ h3).elim
        · exact h1 (.inr ⟨_, _, a, by rw [h3]⟩)
      obtain h1 | ⟨c, h1, hs⟩ | ⟨n, p, rfl⟩ := ht
      · exact ho _ h1 (.inl rfl)
      · exact ho _ h1 (.inr hs)
      · refine ((lt_psi_xiY (π := π) (n := n) hl).1 h).resolve_left fun h2 => h2 ?_
        rw [swapY hu hπ, k]; rfl
    · refine .inr ⟨e, k, ?_⟩
      obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, p, rfl⟩ := hw.psi_shape
      · exact (baseOf_om_zero _).2 nofun
      · have hp : par (.Psi (.Om c) a) = omOf (predT c) := ite_eq_left hs
        have h1 := (par_spec hw trivial).resolve_left (by rw [hp]; exact fun h => by have := prin_omOf (ζ := predT c); rw [h] at this; cases this)
        rw [hp] at h1
        have h2 := size_omOf_predT_lt hs
        have h3 := nm_predT hπ.om.1 hs
        have h4 := nm_omOf (c := predT c)
        have hkc : K E c := fun e he => by
          by_cases k : Lt (.Psi (.Om c) a) e.2
          · exact inC_of_lt (hE e he).2 hπ.om.1 (transY hπ.om.1 hw (hE e he).2 (cxY hw hs) k)
          · have := ((inC_psi_iff.1 (hk e he)).resolve_left k).1; rwa [inC_om] at this
        refine (baseOf_om_succ hs).2 (ih _ (by simp only [Tm.size] at *; omega) h1.1 (K_omOf.2 (K_pred hπ.om.1 hs hkc))
          (by simp only [nm] at hn; omega) (transY h1.1 hw hu h1.2.2.2 h))
      · exact hb (.inr ⟨a, rfl⟩) hl

/-- `x ∈ C(x, u)` で、`x` の中に見える `Ψ_u(a)` の `a` がすべて `x` 未満なら、`Ψ_u(x)` は標準形 -/
theorem psi_nf (hE : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2) (hlt : ∀ e, e ∈ E → Lt e.2 u) (hu : WNF u) (ht : IsTgt u)
    (hx : WNF x) (hk : K E x) (ha : ∀ m d, u = .Xi m d → Lt d x) (hC : inC x x u = true)
    (H : ∀ a, WNF (.Psi u a) → K E (.Psi u a) → nm (.Psi u a) ≤ nm x → Lt a x) : WNF (.Psi u x) :=
  .mk_psi ⟨ht, hu, hx, ha, inC_of_fr (R := u) x hC (fun _ _ k => k) fun l hl => inC_of_lt_node (fr_node hl)
    (lt_new hE hu ht H (wnf_fr hx hl) (fun e he => fr_of_inC x (fun _ hv h1 h2 => h1 (transY (hx.of_mem_subs hv) (hE e he).2 hu h2 (hlt e he)))
      (hk e he) l hl) (nm_subs (fr_spec hl).1) (fr_spec hl).2)⟩

theorem K_psi (hE : ∀ e, e ∈ E → WNF e.1 ∧ WNF e.2) (hy : WNF (.Psi π x)) (hk : K E (.Psi π x)) (hl : ∀ e, e ∈ E → Le x e.1) : K E x :=
  fun e he => by
    by_cases k : Lt (.Psi π x) e.2
    · have hx := hy.psi.aF
      exact inC_mono x x _ e.1 e.2 hy.psi.Ca (fun _ hv h => transY (hx.of_mem_subs hv) hy (hE e he).2 h k)
        fun v hv h => lt_of_lt_of_leY (hx.of_mem_subs hv) hx (hE e he).1 h (hl e he)
    · exact ((inC_psi_iff.1 (hk e he)).resolve_left k).2.1

end MahloOCF.FS
