import MahloV2.FS.Xi

/-! `M_j` の下の近似 -/

namespace MahloOCF.FS

open Tm

variable {A : List (Tm × Tm) → Tm → Tm} {κ : Nat} {a b c d g l p r u v w x y z B D π ζ : Tm} {i j k n m N : Nat} {E E' : List (Tm × Tm)}
  {e f : Ent} {s s' t : List Ent}

theorem dom (hg : WNF g) : ∀ {c c' : List Ent}, (∀ f, f ∈ c → ¬ dl f ⟨2, g, none⟩ ∧ WNF f.d) → (∀ f, f ∈ s → dl f ⟨2, g, none⟩ ∧ WNF f.d) →
    LLt c (c' ++ s) → LLt c c' ∨ c = c'
  | [], [], _, _, _ => .inr rfl
  | [], _ :: _, _, _, _ => .inl trivial
  | e :: c, [], hc, hs, h => by
    have hc := hc e List.mem_cons_self
    cases s with
    | nil => exact (LLt_nil h).elim
    | cons f s =>
      have hs := hs f List.mem_cons_self
      obtain h | ⟨rfl, _⟩ := h
      · exact (hc.1 (h.dl hs.1 hc.2 hs.2 hg)).elim
      · exact (hc.1 hs.1).elim
  | e :: c, f :: c', hc, hs, h => by
    obtain h | ⟨rfl, h⟩ := h
    · exact .inl (.inl h)
    · exact (dom hg (fun f hf => hc f (List.mem_cons_of_mem _ hf)) hs h).imp (fun h => .inr ⟨rfl, h⟩) (congrArg _)

theorem mah_pr (C : Cx A κ j ((g, d) :: E) (.M j)) (hne : ∀ D, d ≠ .Xi j D) : Pr j ((g, d) :: E) (.M j) (up (ge j g) d) g := by
  have ⟨hg, hd⟩ := C.gd.wnf _ List.mem_cons_self
  have hdu := C.lt _ List.mem_cons_self
  have ⟨hsh, hE, kd, _⟩ := C.gd.shape
  have hld := (lt_M_iffY hd C.hj).1 hdu
  -- `d` 自身の項目の引数は `g` 未満
  have hdg : ge j g d = false := by
    refine Bool.eq_false_iff.2 fun h => ?_
    rw [ge_iff] at h
    obtain ⟨π, rfl⟩ | ⟨i, B, rfl, _⟩ | ⟨m, rfl⟩ := hsh
    · have hd : WNF (.Psi π g) := hd
      obtain rfl | ⟨c, rfl, _⟩ | ⟨n, D, rfl⟩ := hd.psi_shape
      · exact absurd h.1.2 nofun
      · exact absurd h.1.2 nofun
      · exact h.2 (hd.psi.act _ _ rfl)
    · exact hne B (by rw [show i = j from h.1.1])
    · exact absurd h.1.2 nofun
  have h0 := up_spec (P := ge j g) (Q := fun x => WNF x ∧ K E x ∧ Le x d) (fun x h n h0 =>
    have hp := (par_spec h.1 n).resolve_left h0
    ⟨hp.1, fun e he => inC_par (hE.wnf e he).2 h.1 n (h.2.1 e he) h0, .inr (lt_of_lt_of_leY hp.1 h.1 hd hp.2.2.2 h.2.2)⟩)
    ⟨hd, kd, .inl rfl⟩
  have w0 : up (ge j g) d = .zero ∨ In ((g, d) :: E) (.M j) (up (ge j g) d) ∧ IsOF (up (ge j g) d) ∧ lev (up (ge j g) d) = j := by
    refine h0.imp id fun ⟨h1, h2, h3, h4, h5⟩ => ?_
    have h5 := h5.resolve_left fun h => by rw [h, hdg] at h1; cases h1
    rw [ge_iff] at h1
    exact ⟨⟨h3, (lt_M_iffY h3 C.hj).2 (Nat.le_of_eq h1.1.1), K_cons.2 ⟨inC_of_lt hd h3 h5, h4⟩⟩,
      ((two_of h3 h2 h1.1.2).spec h3).2.2.2.2.1, h1.1.1⟩
  have hww : WNF (up (ge j g) d) := h0.elim (fun h => h ▸ .zero) (·.2.2.1)
  refine { w0 := w0, wb := hg, kb := C.gd.K_top, ble := fun e he => (C.gd.top e he).1, bB := nofun, bu := ?_, ext := ?_, top := ?_ }
  · exact inC_mono g g d g _ (K_cons.1 C.gd.K_top).1 (fun v hv k => transY (hg.of_mem_subs hv) hd C.wu k hdu) fun _ _ k => k
  · intro z hz nz lz h
    obtain ⟨s, h1, h2, h3⟩ := up_ge (j := j) hg hz.w fun _ => lz
    -- `z` をさかのぼって見つかる、引数が `g` 以上のものは `d` 未満
    have hz1 := up_spec (P := ge j g) (Q := fun x => In ((g, d) :: E) (.M j) x) (fun x h n h0 => h.par C.gd C.wu n h0) hz
    have hlt : up (ge j g) z = .zero ∨ WNF (up (ge j g) z) ∧ isPrincipal (up (ge j g) z) = true ∧ lev (up (ge j g) z) = j ∧ Lt (up (ge j g) z) d := by
      refine hz1.imp id fun ⟨h4, h5, h6⟩ => ?_
      rw [ge_iff] at h4
      exact ⟨h6.w, h5.prin, h4.1.1, Decidable.byContradiction fun k => h4.2 ((two_of h6.w h5 h4.1.2).lt h6.w hd (h6.k _ List.mem_cons_self) k).1⟩
    have w1 : WNF (up (ge j g) z) := hlt.elim (fun h => h ▸ .zero) (·.1)
    have hw := Cx.w0_lt hz.w h nz lz (w0.imp id fun h => ⟨h.1.w, h.2.1.principal, h.2.2⟩)
    have es : ∀ f, f ∈ s → dl f ⟨2, g, none⟩ ∧ WNF f.d := fun f hf => ⟨h3 f hf, (stk_eW hz.w (f := f) (h1 ▸ List.mem_append_right _ hf)).1⟩
    have key : stk (up (ge j g) z) = stk (up (ge j g) d) := by
      by_cases hn : nb d ∧ lev d = j
      · obtain ⟨t, h4, h5, h6⟩ := up_ge (j := j) hg hd fun _ => hn.2
        have h7 : LLt (stk (up (ge j g) z)) (stk d) := by
          obtain h | ⟨a1, a2, a3, a4⟩ := hlt
          · rw [h, stk_zero]
            cases e : stk d with
            | nil => exact stk_ne hn.1 e
            | cons => trivial
          · exact stk_lt a1 hd a2 hn.1.prin (a3.trans hn.2.symm) a4
        rw [h4] at h7
        have h8 := dom hg (fun f hf => ⟨h2 f hf, (stk_eW w1 hf).1⟩) (fun f hf => ⟨h6 f hf, (stk_eW hd (f := f) (h4 ▸ List.mem_append_right _ hf)).1⟩) h7
        rw [h1] at hw
        have h9 := dom hg (fun f hf => ⟨h5 f hf, (stk_eW hww hf).1⟩) es hw
        obtain h8 | h8 := h8
        · obtain h9 | h9 := h9
          · exact (LLt_irrefl (LLt.trs w1 hww (fun _ => stk_eW w1) h8 h9)).elim
          · exact h9.symm
        · exact h8
      · have h4 : up (ge j g) d = .zero := w0.resolve_right fun ⟨h5, h6, h7⟩ => hn (by
          have nd : nb d := Decidable.byContradiction fun k => by rw [up_not k] at h6; exact h6.ne_zero rfl
          refine ⟨nd, Nat.le_antisymm hld ?_⟩
          have h8 := (h0.resolve_left h6.ne_zero).2.2.2.2
          exact h7 ▸ h8.elim (fun h => by rw [h]; exact Nat.le_refl _) lev_le_of_lt_gen)
        rw [h4]
        refine congrArg stk (hlt.resolve_right fun ⟨a1, a2, a3, a4⟩ => ?_)
        have h5 : lev d = j := Nat.le_antisymm hld (a3 ▸ lev_le_of_lt_gen a4)
        obtain ⟨π, rfl⟩ | ⟨i, B, rfl, _⟩ | ⟨m, rfl⟩ := hsh
        · exact hn ⟨trivial, h5⟩
        · exact hn ⟨trivial, h5⟩
        · exact not_lt_isBotY (a3.trans h5.symm) rfl a1 hd ((lt_principal_iff a2 rfl).1 a4)
    refine ⟨s, fun h4 => ?_, key ▸ h1, h3⟩
    rw [h1, h4, List.append_nil, key] at hw
    exact LLt_irrefl hw
  · intro f hf
    by_cases hn : nb d ∧ lev d = j
    · exact have ⟨_, _, h, _⟩ := up_ge (j := j) hg hd fun _ => hn.2; h f hf
    · obtain h | ⟨h5, h6, h7⟩ := w0
      · rw [h, stk_zero] at hf; cases hf
      · have nd : nb d := Decidable.byContradiction fun k => by rw [up_not k] at h6; exact h6.ne_zero rfl
        have h8 := (h0.resolve_left h6.ne_zero).2.2.2.2
        exact (hn ⟨nd, Nat.le_antisymm hld (h7 ▸ h8.elim (fun h => by rw [h]; exact Nat.le_refl _) lev_le_of_lt_gen)⟩).elim

theorem SpP.congr {u u' : Tm} (h : ∀ z, In E u z ↔ In E' u' z) (hf : omegaFixed u' = false → omegaFixed u = false) (S : SpP k E u p) : SpP k E' u' p :=
  ⟨⟨(h _).1 S.mem, fun z hz => S.up z ((h z).2 hz), S.big.imp id fun H z hz => H z ((h z).2 hz)⟩, S.pr,
    fun h1 h2 z hz => S.fx h1 (hf h2) z ((h z).2 hz)⟩

theorem mah_spec (C : Cx A κ j ((g, d) :: E) (.M j)) :
    SpP (κ + 1) ((g, d) :: E) (.M j) (mah A (κ + 1) j ((g, d) :: E)) := by
  have hdu := C.lt _ List.mem_cons_self
  have ⟨hg, hd⟩ := C.gd.wnf _ List.mem_cons_self
  have ⟨hsh, hE, kd, h1, h2⟩ := C.gd.shape
  have h : (∃ D, d = .Xi j D) ∨ ∀ D, d ≠ .Xi j D := by
    cases d with
    | Xi i D => exact (Decidable.em (i = j)).imp (fun h => ⟨D, by rw [h]⟩) fun h _ e => h (by cases e; rfl)
    | _ => exact .inr nofun
  obtain ⟨D, rfl⟩ | hne := h
  · have hd : WNF (.Xi j D) := hd
    rw [mah, ite_eq_left rfl]
    have hgD : Le g D := by
      obtain ⟨_, h⟩ | ⟨_, _, h, h'⟩ | ⟨_, h⟩ := hsh <;> cases h
      exact h'
    have hO : IsOF (.Xi j D) := .inl ⟨_, _, rfl⟩
    cases E with
    | nil => exact (not_lt_zero _ ((lt_OF_omY hO hd .zero).1 (h1 rfl))).elim
    | cons e E =>
      refine SpP.congr (fun z => ?_) (fun h => by cases h) (xi_spec (κ := κ) (A := A) (j := j) (B := D) (g := e.1) (d := e.2) (E := E)
        ⟨C.hA, hE, nofun, fun e he => C.pos e (List.mem_cons_of_mem _ he), h2, hd, kd, C.hj, .inr ⟨_, rfl⟩⟩)
      constructor
      · exact fun h => ⟨h.w, transY h.w hd C.wu h.lt hdu, K_cons.2 ⟨inC_of_lt hd h.w h.lt, h.k⟩⟩
      · intro h
        exact ⟨h.w, coll_xi0 hd z h.w (mono_g h.w hg hd.xi.2.1 (K_cons.1 h.k).1 hgD) h.lt, (K_cons.1 h.k).2⟩
  · have e : mah A (κ + 1) j ((g, d) :: E) = bel A (κ + 1) j ((g, d) :: E) (.M j) (κ + 1) (up (ge j g) d) g := by
      cases d with
      | Xi i D =>
        have hi : i ≠ j := fun e => hne D (by rw [e])
        rw [mah, ite_eq_right hi]
        have := (mah_pr C hne).w0
        refine congrArg (fun w => bel A (κ + 1) j ((g, .Xi i D) :: E) (.M j) (κ + 1) w g) (this.resolve_right fun ⟨_, h1, h2⟩ => hi ?_).symm
        have := (up_spec (P := ge j g) (Q := fun x => WNF x ∧ lev x = i) (fun x h n h0 => have hp := (par_spec h.1 n).resolve_left h0
          ⟨hp.1, hp.2.2.1.trans h.2⟩) (x := .Xi i D) ⟨hd, rfl⟩).resolve_left h1.ne_zero
        exact this.2.2.2.symm.trans h2
      | _ => rfl
    rw [e]
    exact Cx.fin C (mah_pr C hne)

end MahloOCF.FS
