import MahloV2.FS.Nf

/-! 場合ごとの近似の仕様と、その組み立て -/

namespace MahloOCF.FS

open Tm

variable {A : List (Tm × Tm) → Tm → Tm} {κ : Nat} {a b c d g l p r u v w x y z B D π ζ : Tm} {i j k n m N : Nat} {E : List (Tm × Tm)}
  {e f : Ent} {s s' t : List Ent}

/-- `A` で求めた `x` は `C(x, u)` に入る -/
theorem arg_self (hG : Gd ((g, d) :: E)) (hlt : ∀ e, e ∈ (g, d) :: E → Lt e.2 u) (hu : WNF u) (S : SpA κ ((g, d) :: E) g x) :
    inC x x u = true ∧ ∀ v, WNF v → K ((g, d) :: E) v → Lt v g → nm v < nm x → Lt v x := by
  have ⟨wx, xg, kx⟩ := S.mem
  have hd := (hG.wnf _ List.mem_cons_self).2
  have H v (hv : WNF v) (kv : K ((g, d) :: E) v) (h1 : Lt v g) (h2 : nm v < nm x) : Lt v x := Decidable.byContradiction fun k => by
    obtain rfl | k := le_of_not_ltY hv wx k
    · exact Nat.lt_irrefl _ h2
    · exact Nat.not_le_of_lt h2 (S.up v ⟨hv, h1, kv⟩ trivial k).2
  refine ⟨self_inC (g := g) (E := (g, d) :: E) (fun e he => ⟨(hG.wnf e he).2, hlt e he⟩) hu (fun v hv kv h1 h2 _ => H v hv (K_cons.1 kv).2 h1 h2)
    wx (K_cons.2 ⟨inC_mono x g d g u (K_cons.1 kx).1 (fun v hv k => transY (wx.of_mem_subs hv) hd hu k (hlt _ List.mem_cons_self))
      fun _ _ k => k, kx⟩) (Nat.le_refl _) (Nat.le_refl _), H⟩

theorem inC_one (h : g ≠ .zero) : inC one g d = true :=
  inC_psi_iff.2 (.inr ⟨by rw [inC_om]; exact inC_zero _ _, inC_zero _ _, zero_lt h⟩)

theorem inC_succT (h : inC x g d = true) (hg : g ≠ .zero) : inC (succT x) g d = true := by
  induction x with
  | zero => exact inC_one hg
  | plus a b _ ih =>
    rw [inC_plus, Bool.and_eq_true] at h
    rw [succT, inC_plus, h.1, ih h.2]; rfl
  | _ => simp only [succT, inC_plus, h, inC_one hg, Bool.and_true]

/-! ### `Ω_c`（`c` は `0` か後続） -/

theorem le_omOf (hc : WNF c) : Le c (omOf c) := by
  unfold omOf; split
  · exact .inl rfl
  · exact .inr (lt_om_selfY (by show isNF (.Om c) = true; simp only [isNF, Bool.and_eq_true, Bool.not_eq_true']; exact ⟨hc, (Bool.not_eq_true _).mp ‹_›⟩))

/-- `Ω_c` 未満の和でない項は、`Ω_c` への崩壊か、`Ω_{c-1}` 以下 -/
theorem om_case (hu : WNF (.Om c)) (ht : c = .zero ∨ isSucc c = true) (hz : WNF z) (pz : isPrincipal z = true) (h : Lt z (.Om c)) :
    (∃ a, z = .Psi (.Om c) a) ∨ isSucc c = true ∧ Le z (omOf (predT c)) := by
  have hc := hu.om.1
  have h1 (h : Lt z c) : isSucc c = true ∧ Le z (omOf (predT c)) := by
    obtain rfl | hs := ht
    · exact (not_lt_zero _ h).elim
    have hp := predT_WNF hc hs
    exact ⟨hs, le_transY hz hp (wnf_omOf hp) (le_of_not_ltY hp hz fun k => lt_pred_absurd hc hs hz h k) (le_omOf hp)⟩
  -- `Ω_ζ`（`ζ < c`）は `Ω_{c-1}` 以下
  have h2 (ζ : Tm) (hζ : WNF (.Om ζ)) (h : Lt ζ c) : isSucc c = true ∧ Le (.Om ζ) (omOf (predT c)) := by
    obtain rfl | hs := ht
    · exact (not_lt_zero _ h).elim
    have hp := predT_WNF hc hs
    have h3 : Le ζ (predT c) := le_of_not_ltY hp hζ.om.1 fun k => lt_pred_absurd hc hs hζ.om.1 h k
    refine ⟨hs, ?_⟩
    unfold omOf; split <;> rename_i hf
    · obtain rfl | h3 := h3
      · exact nomatch hζ.om.2.symm.trans hf
      · obtain ⟨m, e⟩ | hO := fixed_shape hp hf
        · rw [e] at h3 hp ⊢
          exact .inr ((lt_M_iffY hζ hp.M).2 (by have := (lt_M_iffY hζ.om.1 hp.M).1 h3; have := hp.M; simp only [lev]; omega))
        · exact .inr ((lt_om_OFG hO hp).2 h3)
    · exact le_om_of_leY h3
  obtain nz | ⟨m, rfl⟩ := nb_or_M pz
  · obtain ⟨ζ, rfl⟩ | hO | ⟨c', a, rfl⟩ := shape_prinOF hz pz nz.bot
    · exact .inr (h2 ζ hz (lt_om_iffG.1 h))
    · exact .inr (h1 ((lt_OF_omY hO hz hc).1 h))
    · obtain rfl | h3 := (lt_psiOm_omY hz hc).1 h
      · exact .inl ⟨a, rfl⟩
      · have ⟨h4, h5⟩ := h2 c' hz.psi.piF h3
        exact .inr ⟨h4, .inr (lt_of_lt_of_leY hz hz.psi.piF (wnf_omOf (predT_WNF hc h4)) (lt_psi_targetY hz) h5)⟩
  · exact .inr (h1 ((lt_M_omY hz.M hu).1 h))

/-- `Ω_{c-1} < Ψ_{Ω_c}(a)` -/
theorem omOf_pred_lt (h : WNF (.Psi (.Om c) a)) (hs : isSucc c = true) : Lt (omOf (predT c)) (.Psi (.Om c) a) :=
  (baseOf_om_succ hs).1 ((goodYL (wnf_list1 h)).base_self (mem_subsL_self (by simp)))

theorem om_spec (hA : g ≠ .zero → SpA κ ((g, d) :: E) g (A ((g, d) :: E) g)) (hG : Gd ((g, d) :: E))
    (hlt : ∀ e, e ∈ (g, d) :: E → Lt e.2 (.Om c)) (hu : WNF (.Om c)) (hk : K ((g, d) :: E) (.Om c)) (ht : c = .zero ∨ isSucc c = true) :
    SpP (κ + 1) ((g, d) :: E) (.Om c) (om A c ((g, d) :: E)) := by
  have hc := hu.om.1
  have hT : IsTgt (.Om c) := ht.imp (by rintro rfl; rfl) fun h => .inl ⟨c, rfl, h⟩
  have ⟨hg, hd⟩ := hG.wnf _ List.mem_cons_self
  have hge := hG.top
  -- `Ψ_{Ω_c}(a)` の引数は `g` 未満
  have hB a (hy : WNF (.Psi (.Om c) a)) (ky : K ((g, d) :: E) (.Psi (.Om c) a)) : Lt a g := by
    by_cases k : Lt (.Psi (.Om c) a) d
    · have h1 := hlt _ List.mem_cons_self
      have hO (hO : IsOF d ∨ ∃ m, d = .M m) : False := by
        have h2 : Lt d c := by
          obtain hO | ⟨m, rfl⟩ := hO
          · exact (lt_OF_omY hO hd hc).1 h1
          · exact (lt_M_omY hd.M hu).1 h1
        obtain rfl | hs := ht
        · exact not_lt_zero _ h2
        · exact Lt.asymmY hd hy (transY hd hc hy h2 (cxY hy hs)) k
      cases hG with
      | cons _ _ _ _ _ _ _ h7 _ =>
        obtain ⟨π, rfl⟩ | ⟨j, B, rfl, _⟩ | ⟨j, rfl⟩ := h7
        · obtain h | ⟨c', h, _⟩ | ⟨n, p, h⟩ := hd.psi_shape
          · subst h
            have := le_antisymmY hc .zero ((goodYL (wnf_list2 hy hd)).le_of_lt_psiOm_psiOm (mem_subsL_self (by simp)) (mem_subsL_self (by simp)) k)
              ((lt_psiOm_omY hd hc).1 h1)
            subst this; exact lt_psi_psi_same.1 k
          · subst h
            have := le_antisymmY hc hd.psi.piF.om.1 ((goodYL (wnf_list2 hy hd)).le_of_lt_psiOm_psiOm (mem_subsL_self (by simp)) (mem_subsL_self (by simp)) k)
              ((lt_psiOm_omY hd hc).1 h1)
            subst this; exact lt_psi_psi_same.1 k
          · exact (hO (.inl (.inr ⟨n, p, g, by rw [h]⟩))).elim
        · exact (hO (.inl (.inl ⟨_, _, rfl⟩))).elim
        · exact (hO (.inr ⟨_, rfl⟩)).elim
    · exact ((inC_psi_iff.1 (ky _ List.mem_cons_self)).resolve_left k).2.2
  have ka a (hy : WNF (.Psi (.Om c) a)) (ky : K ((g, d) :: E) (.Psi (.Om c) a)) : In ((g, d) :: E) g a :=
    ⟨hy.psi.aF, hB a hy ky, K_psi hG.wnf hy ky fun e he => .inr (lt_of_lt_of_leY hy.psi.aF hg (hG.wnf e he).1 (hB a hy ky) (hge e he).1)⟩
  rw [om]
  split <;> rename_i h0
  · -- `Ψ_{Ω_c}(a)` は無い
    generalize hr : (if c = .zero then .zero else omOf (predT c)) = r
    have hno : ∀ z, In ((g, d) :: E) (.Om c) z → isPrincipal z = true → ¬ Lt r z := fun z hz pz k => by
      obtain ⟨a, rfl⟩ | ⟨hs, h⟩ := om_case hu ht hz.w pz hz.lt
      · have := hB a hz.w hz.k; rw [h0] at this; exact not_lt_zero _ this
      · rw [ite_eq_right (by rintro rfl; cases hs)] at hr
        subst hr
        exact not_lt_of_leY hz.w (wnf_omOf (predT_WNF hc hs)) h k
    refine ⟨⟨?_, fun z hz pz k => (hno z hz pz k).elim, .inr hno⟩, ?_, fun _ _ z hz hf => hno z hz (fixed_principal hf)⟩
    · obtain rfl | hs := ht
      · rw [ite_eq_left rfl] at hr; subst hr; exact ⟨.zero, zero_lt nofun, K_zero⟩
      · rw [ite_eq_right (by rintro rfl; cases hs)] at hr
        subst hr
        have hp := predT_WNF hc hs
        refine ⟨wnf_omOf hp, ?_, K_omOf.2 (K_pred hc hs (K_om.1 hk))⟩
        have h1 := lt_predT hc hs
        unfold omOf; split
        · exact transY hp hc hu h1 (lt_om_selfY hu)
        · exact lt_om_iffG.2 h1
    · rw [← hr]; split
      · exact .inl rfl
      · exact .inr prin_omOf
  · have S := hA h0
    generalize A ((g, d) :: E) g = x at *
    have ⟨hC, hH⟩ := arg_self hG hlt hu S
    have hq : WNF (.Psi (.Om c) x) := psi_nf hG.wnf hlt hu hT S.mem.w S.mem.k nofun hC fun a hy ky hn => by
      have := ka a hy ky
      exact hH a this.w this.k this.lt (by simp only [nm] at hn; omega)
    have hlow {z : Tm} (hz : WNF z) (h : isSucc c = true ∧ Le z (omOf (predT c))) : ¬ Lt (.Psi (.Om c) x) z :=
      Lt.asymmY hz hq (lt_of_le_of_ltY hz (wnf_omOf (predT_WNF hc h.1)) hq h.2 (omOf_pred_lt hq h.1))
    refine ⟨⟨⟨hq, lt_psi_targetY hq, fun e he => inC_psi_iff.2 (.inr ⟨hk e he, S.mem.k e he,
      lt_of_lt_of_leY S.mem.w hg (hG.wnf e he).1 S.mem.lt (hge e he).1⟩)⟩, fun z hz pz k => ?_, ?_⟩, .inr rfl, fun _ _ z hz hf k => ?_⟩
    · obtain ⟨a, rfl⟩ | h := om_case hu ht hz.w pz hz.lt
      · have := S.up a (ka a hz.w hz.k) trivial (lt_psi_psi_same.1 k)
        simp only [nm]; exact ⟨by omega, by omega⟩
      · exact (hlow hz.w h k).elim
    · refine S.big.imp (fun h => by simp only [nm]; omega) fun h z hz pz k => ?_
      obtain ⟨a, rfl⟩ | h' := om_case hu ht hz.w pz hz.lt
      · exact h a (ka a hz.w hz.k) trivial (lt_psi_psi_same.1 k)
      · exact hlow hz.w h' k
    · obtain ⟨a, rfl⟩ | h' := om_case hu ht hz.w (fixed_principal hf) hz.lt
      · cases hf
      · exact hlow hz.w h' k

/-! ### `Ω_c`（`c` は極限） -/

theorem lim_spec (hE : Gd E) (hpos : ∀ e, e ∈ E → e.1 ≠ .zero) (hk1 : 1 ≤ k) (hu : WNF (.Om c)) (h0 : c ≠ .zero)
    (hs : ¬ isSucc c = true) (S : SpA k E c x) : SpP k E (.Om c) (omOf x) := by
  have hc := hu.om.1
  have ⟨wx, xc, kx⟩ := S.mem
  have wo := wnf_omOf wx
  have hfx {z : Tm} (hz : In E (.Om c) z) (hf : omegaFixed z = true) (h : Lt z c) (k' : Lt (omOf x) z) : False :=
    S.fx hk1 hu.om.2 z ⟨hz.w, h, hz.k⟩ hf (lt_of_le_of_ltY wx wo hz.w (le_omOf wx) k')
  have hlt {z : Tm} (hz : In E (.Om c) z) (hf : omegaFixed z = true) : Lt z c := by
    obtain ⟨m, rfl⟩ | hO := fixed_shape hz.w hf
    · exact (lt_M_omY hz.w.M hu).1 hz.lt
    · exact (lt_OF_omY hO hz.w hc).1 hz.lt
  refine ⟨⟨⟨wo, ?_, K_omOf.2 kx⟩, fun z hz pz k' => ?_, .inl ?_⟩, .inr prin_omOf, fun _ _ z hz hf k' => hfx hz hf (hlt hz hf) k'⟩
  · unfold omOf; split
    · exact transY wx hc hu xc (lt_om_selfY hu)
    · exact lt_om_iffG.2 xc
  · have key {ζ : Tm} (h1 : In E c ζ) (h2 : Lt x ζ) (h3 : nm ζ + 1 ≤ nm z) : k ≤ nm z ∧ nm (omOf x) ≤ nm z := by
      have := S.up ζ h1 trivial h2
      have := nm_omOf (c := x)
      exact ⟨by omega, by omega⟩
    obtain nz | ⟨m, rfl⟩ := nb_or_M pz
    · obtain ⟨ζ, rfl⟩ | hO | ⟨c', a, rfl⟩ := shape_prinOF hz.w pz nz.bot
      · exact key ⟨hz.w.om.1, lt_om_iffG.1 hz.lt, K_om.1 hz.k⟩ ((omOf_lt wx hz.w k').2.1 _ rfl) (Nat.le_refl _)
      · exact (hfx hz hO.fixed (hlt hz hO.fixed) k').elim
      · have h1 := (omOf_lt wx hz.w k').2.2 _ _ rfl
        have hc' := hz.w.psi.piF.om.1
        have h2 : Lt c' c := ((lt_psiOm_omY hz.w hc).1 hz.lt).resolve_left fun e => by
          subst e
          obtain h | ⟨_, h, h'⟩ | ⟨_, _, h⟩ := hz.w.psi_shape <;> cases h
          · exact h0 rfl
          · exact hs h'
        refine key ⟨hc', h2, fun e he => ?_⟩ h1 (by simp only [nm]; omega)
        by_cases k : Lt (.Psi (.Om c') a) e.2
        · refine inC_of_lt (hE.wnf e he).2 hc' (transY hc' hz.w (hE.wnf e he).2 ?_ k)
          obtain h | ⟨_, h, h'⟩ | ⟨_, _, h⟩ := hz.w.psi_shape <;> cases h
          · exact (not_lt_zero _ h1).elim
          · exact cxY hz.w h'
        · have := ((inC_psi_iff.1 (hz.k e he)).resolve_left k).1; rwa [inC_om] at this
    · exact (hfx hz rfl (hlt hz rfl) k').elim
  · refine Nat.le_trans (S.big.resolve_right fun h => h (succT x) ⟨succT_WNF wx, ?_, fun e he => ?_⟩ trivial (lt_succT x)) nm_le_omOf
    · exact (succT_leY wx hc xc).resolve_left fun e => hs (e ▸ isSucc_succT x)
    · exact inC_succT (kx e he) (hpos e he)

end MahloOCF.FS
