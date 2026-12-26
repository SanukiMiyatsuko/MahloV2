/-! 整列順序についての一般的な補題。どれも選択公理も排中律も使わない。 -/

namespace SideMushroom

variable {A B : Type} {la : A → A → Prop} {lb : B → B → Prop}

/-- 狭義の整列順序（三分律つき） -/
structure WO (lt : A → A → Prop) : Prop where
  irr : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  wf : WellFounded lt

/-! ## 両向きの埋め込みから言えること -/

/-- `a` と `b` が、それぞれの順序の同じ位置にあること（`a` 未満の元と `b` 未満の元が二重否定つきで対応する） -/
def Same (ha : WO la) (lb : B → B → Prop) : A → B → Prop :=
  ha.wf.fix fun _ ih b => (∀ a' h, ¬¬ ∃ b', lb b' b ∧ ih a' h b') ∧ ∀ b', lb b' b → ¬¬ ∃ a' h, ih a' h b'

/-- `Same` の展開した形 -/
def IsSame (la : A → A → Prop) (lb : B → B → Prop) (R : A → B → Prop) : Prop :=
  ∀ a b, R a b ↔ (∀ a', la a' a → ¬¬ ∃ b', lb b' b ∧ R a' b') ∧ ∀ b', lb b' b → ¬¬ ∃ a', la a' a ∧ R a' b'

theorem same (ha : WO la) : IsSame la lb (Same ha lb) := fun _ _ => by
  rw [Same, WellFounded.fix_eq]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => not_congr (not_congr
    (exists_congr fun _ => ⟨fun ⟨h, k⟩ => ⟨h, k⟩, fun ⟨h, k⟩ => ⟨h, k⟩⟩))

theorem IsSame.symm {R : A → B → Prop} (h : IsSame la lb R) : IsSame lb la fun b a => R a b := fun b a =>
  (h a b).trans And.comm

theorem IsSame.uniq {R : A → B → Prop} (h : IsSame la lb R) (ha : WO la) (hb : WO lb) :
    ∀ {a b b'}, R a b → R a b' → b = b' := by
  intro a
  induction a using ha.wf.induction with
  | h a ih =>
    have H : ∀ {b b'}, R a b → R a b' → ¬ lb b b' := fun {b b'} h1 h2 hl =>
      ((h _ _).1 h2).2 b hl fun ⟨a', h3, h4⟩ => ((h _ _).1 h1).1 a' h3 fun ⟨c, h5, h6⟩ =>
        hb.irr _ (ih a' h3 h6 h4 ▸ h5)
    intro b b' h1 h2
    exact ((hb.tri b b').resolve_left (H h1 h2)).resolve_right (H h2 h1)

theorem IsSame.lt {R : A → B → Prop} (h : IsSame la lb R) (ha : WO la) (hb : WO lb) {a a' : A} {b b' : B}
    (h1 : R a b) (h2 : R a' b') (hl : la a a') : lb b b' := by
  have H : ¬¬ lb b b' := fun k => ((h _ _).1 h2).1 a hl fun ⟨c, h3, h4⟩ => k (h.uniq ha hb h4 h1 ▸ h3)
  obtain k | k | k := hb.tri b b'
  · exact k
  · exact (H fun k' => hb.irr _ (k ▸ k')).elim
  · exact (H fun k' => hb.irr _ (hb.trans k k')).elim

/-- 整礎な順序では、性質を満たす元があれば最小のものがないことはない -/
theorem WO.least (hb : WO lb) {P : B → Prop} : ∀ b, P b → ¬¬ ∃ c, (c = b ∨ lb c b) ∧ P c ∧ ∀ d, lb d c → ¬ P d := by
  intro b
  induction b using hb.wf.induction with
  | h b ih => exact fun h k => k ⟨b, .inl rfl, h, fun d hd hP => ih d hd hP fun ⟨c, h1, h2⟩ =>
      k ⟨c, .inr (h1.elim (· ▸ hd) (hb.trans · hd)), h2⟩⟩

theorem IsSame.total {R : A → B → Prop} (h : IsSame la lb R) (ha : WO la) (hb : WO lb) {f : A → B}
    (hf : ∀ {a a'}, la a a' → lb (f a) (f a')) : ∀ a, ¬¬ ∃ b, (b = f a ∨ lb b (f a)) ∧ R a b := by
  intro a
  induction a using ha.wf.induction with
  | h a ih =>
    refine fun k => hb.least (P := fun b => ∀ a', la a' a → ¬¬ ∃ b', lb b' b ∧ R a' b') (f a)
      (fun a' h1 k' => ih a' h1 fun ⟨b, h2, h3⟩ => k' ⟨b, h2.elim (· ▸ hf h1) (hb.trans · (hf h1)), h3⟩)
      fun ⟨b, h1, h2, h3⟩ => k ⟨b, h1, (h a b).2 ⟨h2, fun b' h4 k' => h3 b' h4 fun a' h5 k2 => h2 a' h5 fun ⟨c, h6, h7⟩ => ?_⟩⟩
    obtain h8 | h8 | h8 := hb.tri b' c
    · exact ((h _ _).1 h7).2 b' h8 fun ⟨a2, h9, h10⟩ => k' ⟨a2, ha.trans h9 h5, h10⟩
    · exact k' ⟨a', h5, h8 ▸ h7⟩
    · exact k2 ⟨c, h8, h7⟩

/-- 両向きの狭義単調な写像があれば、順序を保つ対応 `R` で、どの元にも相手がないことはないものがある。
（古典論理では `R` は順序同型になる。） -/
theorem corr (ha : WO la) (hb : WO lb) {f : A → B} {g : B → A} (hf : ∀ {a a'}, la a a' → lb (f a) (f a'))
    (hg : ∀ {b b'}, lb b b' → la (g b) (g b')) : ∃ R : A → B → Prop,
      (∀ {a a' b b'}, R a b → R a' b' → (la a a' ↔ lb b b')) ∧ (∀ a, ¬¬ ∃ b, R a b) ∧ ∀ b, ¬¬ ∃ a, R a b :=
  have h := same (lb := lb) ha
  ⟨_, fun h1 h2 => ⟨h.lt ha hb h1 h2, h.symm.lt hb ha h1 h2⟩, fun a k => h.total ha hb hf a fun ⟨b, _, h⟩ => k ⟨b, h⟩,
    fun b k => h.symm.total hb ha hg b fun ⟨a, _, h⟩ => k ⟨a, h⟩⟩

/-! ## 基本列 -/

/-- 基本列 `fs a n`（`a[n]`）の性質。`a` 未満の元があるとき（`a ≠ 0`）だけ意味を持つ -/
structure FS (lt : A → A → Prop) (fs : A → Nat → A) : Prop where
  down : ∀ {a b} n, lt b a → lt (fs a n) a
  mono : ∀ {a m n}, m ≤ n → fs a m = fs a n ∨ lt (fs a m) (fs a n)
  /-- 共終性 -/
  cof : ∀ {a b}, lt b a → ∃ n, b = fs a n ∨ lt b (fs a n)
  /-- バッハマン性 -/
  bach : ∀ {a b n}, lt (fs a n) b → lt b a → fs a n = fs b 0 ∨ lt (fs a n) (fs b 0)

/-! ### ノルムから作る基本列 -/

/-- ノルム `N`。値が `k` 以下の元は `enum k` に並んでいて、最小元 `z` の値は最小 -/
structure Nm (lt : A → A → Prop) where
  N : A → Nat
  enum : Nat → List A
  mem : ∀ {a k}, N a ≤ k → a ∈ enum k
  z : A
  z_le : ∀ a, a = z ∨ lt z a
  z_min : ∀ a, N z ≤ N a

variable [DecidableRel la] [DecidableRel lb]

/-- 列 `l` の元のうち条件 `p` を満たす最大のもの（`x` 以下しか無ければ `x`） -/
def maxOf (lt : A → A → Prop) [DecidableRel lt] (p : A → Prop) [DecidablePred p] (x : A) : List A → A
  | [] => x
  | a :: l => maxOf lt p (if p a ∧ lt x a then a else x) l

theorem maxOf_spec (ha : WO la) {p : A → Prop} [DecidablePred p] : ∀ {l : List A} {x}, p x →
    p (maxOf la p x l) ∧ (x = maxOf la p x l ∨ la x (maxOf la p x l)) ∧ ∀ a, a ∈ l → p a →
      a = maxOf la p x l ∨ la a (maxOf la p x l)
  | [], _, h => ⟨h, .inl rfl, nofun⟩
  | a :: l, x, h => by
    have tr {a b c} (h1 : a = b ∨ la a b) (h2 : b = c ∨ la b c) : a = c ∨ la a c :=
      h1.elim (· ▸ h2) fun h1 => .inr (h2.elim (· ▸ h1) (ha.trans h1))
    rw [maxOf]
    split <;> rename_i k
    · have ⟨h1, h2, h3⟩ := maxOf_spec ha (l := l) k.1
      exact ⟨h1, tr (.inr k.2) h2, fun b hb hp => (List.mem_cons.1 hb).elim (· ▸ h2) (h3 b · hp)⟩
    · have ⟨h1, h2, h3⟩ := maxOf_spec ha (l := l) h
      refine ⟨h1, h2, fun b hb hp => (List.mem_cons.1 hb).elim (fun e => tr ?_ h2) (h3 b · hp)⟩
      subst e
      obtain h4 | h4 | h4 := ha.tri x b
      · exact absurd ⟨hp, h4⟩ k
      · exact .inl h4.symm
      · exact .inr h4

/-- `a[n]` は `N b ≤ N a + n` を満たす `b < a` のうち最大のもの -/
def Nm.fs (N : Nm la) (a : A) (n : Nat) : A := maxOf la (fun b => la b a ∧ N.N b ≤ N.N a + n) N.z (N.enum (N.N a + n))

theorem Nm.fs_spec (N : Nm la) (ha : WO la) {a b : A} (n : Nat) (h : la b a) :
    (la (N.fs a n) a ∧ N.N (N.fs a n) ≤ N.N a + n) ∧ ∀ c, la c a → N.N c ≤ N.N a + n → c = N.fs a n ∨ la c (N.fs a n) := by
  have hz : la N.z a := (N.z_le a).resolve_left fun e => (N.z_le b).elim (fun e' => ha.irr _ (e' ▸ e ▸ h))
    fun h' => ha.irr _ (ha.trans h' (e ▸ h))
  have ⟨h1, _, h3⟩ := maxOf_spec (l := N.enum (N.N a + n)) ha (p := fun b => la b a ∧ N.N b ≤ N.N a + n)
    ⟨hz, Nat.le_trans (N.z_min a) (Nat.le_add_right _ _)⟩
  exact ⟨h1, fun c h4 h5 => h3 c (N.mem h5) ⟨h4, h5⟩⟩

/-- 最小元の基本列は最小元 -/
theorem Nm.fs_zero (N : Nm la) {a : A} (h : ∀ b, ¬ la b a) (n : Nat) : N.fs a n = N.z := by
  have : ∀ l, maxOf la (fun b => la b a ∧ N.N b ≤ N.N a + n) N.z l = N.z := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => rw [maxOf, ite_eq_right fun k => h b k.1.1]; exact ih
  exact this _

theorem Nm.isFS (N : Nm la) (ha : WO la) : FS la N.fs where
  down n h := (N.fs_spec ha n h).1.1
  mono {a m n} h := by
    obtain e | h0 := N.z_le a
    · have k : ∀ b, ¬ la b a := fun b k => (N.z_le b).elim (fun e' => ha.irr _ (e' ▸ e ▸ k)) fun h' => ha.irr _ (ha.trans h' (e ▸ k))
      exact .inl ((N.fs_zero k m).trans (N.fs_zero k n).symm)
    · have h1 := (N.fs_spec ha m h0).1
      exact (N.fs_spec ha n h0).2 _ h1.1 (Nat.le_trans h1.2 (Nat.add_le_add_left h _))
  cof {a b} h := ⟨N.N b, (N.fs_spec ha _ h).2 b h (Nat.le_add_left _ _)⟩
  bach {a b n} h1 h2 := by
    refine (N.fs_spec ha 0 h1).2 _ h1 (Nat.le_trans (N.fs_spec ha n h2).1.2 ?_)
    refine Nat.le_of_not_lt fun h => ?_
    exact ((N.fs_spec ha n h2).2 b h2 (Nat.le_of_lt h)).elim (fun e => ha.irr _ (e ▸ h1)) fun h3 => ha.irr _ (ha.trans h1 h3)

/-- 後続 `a`（すぐ下の元が `b`）で `N b ≤ N a` なら `a[n] = b` -/
theorem Nm.fs_succ (N : Nm la) (ha : WO la) {a b : A} (h : la b a) (h1 : ∀ c, la c a → c = b ∨ la c b) (h2 : N.N b ≤ N.N a)
    (n : Nat) : N.fs a n = b := by
  have ⟨h3, h4⟩ := N.fs_spec ha n h
  exact (h1 _ h3.1).elim id fun h5 => (h4 b h (Nat.le_trans h2 (Nat.le_add_right _ _))).elim Eq.symm fun h6 =>
    (ha.irr _ (ha.trans h5 h6)).elim

/-! ### 基本列に沿った順序同型 -/

/-- `h a` が、`h (a[n])` のどれよりも大きい最小の元であること -/
def Tight (la : A → A → Prop) (lb : B → B → Prop) (fs : A → Nat → A) (h : A → B) : Prop :=
  ∀ a, (∀ b n, la b a → lb (h (fs a n)) (h a)) ∧ ∀ b, lb b (h a) → ∃ n, (∃ c, la c a) ∧ (b = h (fs a n) ∨ lb b (h (fs a n)))

omit [DecidableRel la] [DecidableRel lb] in
theorem Tight.lt {fs : A → Nat → A} {h : A → B} (H : Tight la lb fs h) (ha : WO la) (hb : WO lb) (F : FS la fs) :
    ∀ {a b}, la b a → lb (h b) (h a) := by
  intro a
  induction a using ha.wf.induction with
  | h a ih =>
    intro b hl
    have ⟨n, h1⟩ := F.cof hl
    have h2 := (H a).1 b n hl
    exact h1.elim (fun e => e ▸ h2) fun h1 => hb.trans (ih _ (F.down n hl) h1) h2

/-- 条件 `P` を満たす数があるとき、小さい方から探して一つ見つける -/
def search {P : Nat → Prop} [DecidablePred P] (h : ∃ n, P n) : {n // P n} :=
  have H : WellFounded fun a b : Nat => a = b + 1 ∧ ∀ k, k ≤ b → ¬ P k := ⟨fun b => by
    obtain ⟨n, hn⟩ := h
    generalize hk : n - b = k
    induction k generalizing b with
    | zero => exact ⟨_, fun _ h => absurd hn (h.2 n (Nat.le_of_sub_eq_zero hk))⟩
    | succ k ih => exact ⟨_, fun a h => ih a (by have := h.1; omega)⟩⟩
  H.fix (C := fun n => (∀ k, k < n → ¬ P k) → {n // P n}) (fun n ih h => if hn : P n then ⟨n, hn⟩ else
    have h' : ∀ k, k ≤ n → ¬ P k := fun k hk => (Nat.lt_or_eq_of_le hk).elim (h k) fun e => e ▸ hn
    ih (n + 1) ⟨rfl, h'⟩ fun k hk => h' k (Nat.le_of_lt_succ hk)) 0 fun _ h => absurd h (Nat.not_lt_zero _)

/-- `b ≤ h a` から始めて、基本列に沿って下りながら `h a' = b` となる `a'` を見つける -/
def Tight.find {fs : A → Nat → A} {h : A → B} (H : Tight la lb fs h) (ha : WO la) (F : FS la fs) [DecidableEq B] (b : B) (a : A) :
    (b = h a ∨ lb b (h a)) → {a' // h a' = b} :=
  ha.wf.fix (C := fun a => (b = h a ∨ lb b (h a)) → {a' // h a' = b}) (fun a ih hb =>
    if e : b = h a then ⟨a, e.symm⟩ else
      have k := (H a).2 b (hb.resolve_left e)
      have ⟨n, hn⟩ := search (P := fun n => b = h (fs a n) ∨ lb b (h (fs a n))) (k.imp fun _ h => h.2)
      ih (fs a n) (k.elim fun _ ⟨⟨_, h⟩, _⟩ => F.down n h) hn) a

/-- 順序同型 -/
structure Iso (la : A → A → Prop) (lb : B → B → Prop) where
  to : A → B
  inv : B → A
  left : ∀ a, inv (to a) = a
  right : ∀ b, to (inv b) = b
  lt : ∀ {a a'}, la a a' ↔ lb (to a) (to a')

/-- 基本列に沿ってぴったり進む `h : A → B` と、逆向きの埋め込み `g : B → A` があれば、`h` は順序同型。
逆写像は、`g b` から基本列を下って探せば計算できる -/
def Tight.iso {fs : A → Nat → A} {h : A → B} (H : Tight la lb fs h) (ha : WO la) (hb : WO lb) (F : FS la fs) [DecidableEq B]
    {g : B → A} (hg : ∀ {b b'}, lb b b' → la (g b) (g b')) : Iso la lb :=
  have hl {a b} : la a b → lb (h a) (h b) := H.lt ha hb F
  have hn {b c} (h1 : lb b c) : c = b ∨ lb c b → False := fun k => hb.irr _ (k.elim (fun e => e ▸ h1) (hb.trans h1))
  have hi {a b} (k : lb (h a) (h b)) : la a b := (ha.tri a b).elim id fun k' => (hn k (k'.imp (congrArg h ·.symm) hl)).elim
  have hgb (b : B) : b = h (g b) ∨ lb b (h (g b)) := by
    induction b using hb.wf.induction with
    | h b ih =>
      exact (hb.tri b (h (g b))).elim .inr fun k => k.imp id fun k => (hn (hl (hg k)) (ih _ k)).elim
  { to := h
    inv := fun b => (H.find ha F b (g b) (hgb b)).1
    left := fun a => by
      have e := (H.find ha F (h a) (g (h a)) (hgb _)).2
      exact (ha.tri _ a).elim (fun k => (hn (hl k) (.inl e.symm)).elim) fun k => k.elim id fun k => (hn (hl k) (.inl e)).elim
    right := fun b => (H.find ha F b (g b) (hgb b)).2
    lt := ⟨hl, hi⟩ }

/-! ### 大きさの見積もりから作る順序同型 -/

/-- 列の元のうち条件 `p` を満たす最小のもの（`d` 以上しか無ければ `d`） -/
def minOf (lt : A → A → Prop) [DecidableRel lt] (p : A → Bool) (d : A) : List A → A
  | [] => d
  | a :: l => let m := minOf lt p d l; if p a ∧ lt a m then a else m

theorem minOf_eq (ha : WO la) {p : A → Bool} {d a : A} {l : List A} (h1 : a ∈ l) (h2 : p a) (h3 : a = d ∨ la a d)
    (h4 : ∀ c, p c → ¬ la c a) : minOf la p d l = a := by
  have low : ∀ l, a = minOf la p d l ∨ la a (minOf la p d l) := fun l => by
    induction l with
    | nil => exact h3
    | cons c l ih =>
      simp only [minOf]; split <;> rename_i k
      · exact ((ha.tri a c).elim .inr fun k' => .inl (k'.resolve_right (h4 c k.1)))
      · exact ih
  refine ((low l).resolve_right ?_).symm
  clear h3
  induction l with
  | nil => cases h1
  | cons c l ih =>
    simp only [minOf]
    obtain rfl | h1 := List.mem_cons.1 h1
    · split <;> rename_i k
      · exact ha.irr _
      · exact fun k' => k ⟨h2, k'⟩
    · split <;> rename_i k
      · exact fun k' => ih h1 (ha.trans k' k.2)
      · exact ih h1

omit [DecidableRel la] [DecidableRel lb] in
theorem IsSame.stable {R : A → B → Prop} (h : IsSame la lb R) {a b} (k : ¬¬ R a b) : R a b :=
  (h a b).2 ⟨fun a' h1 k' => k fun k => ((h a b).1 k).1 a' h1 k', fun b' h1 k' => k fun k => ((h a b).1 k).2 b' h1 k'⟩

variable [DecidableEq A] [DecidableEq B]

/-- `a` と同じ位置の元。`l a` から候補を選び、`a` 未満の元の相手（`r c` から探す）になっていないものの最小を取る -/
def pos (ha : WO la) (lb : B → B → Prop) [DecidableRel lb] (f : A → B) (l : A → List B) (r : B → List A) : A → B :=
  ha.wf.fix fun a ih => minOf lb (fun c => !(r c).any fun a' => if h : la a' a then ih a' h = c else false) (f a) (l a)

/-- 両向きの埋め込み `f`・`g` があり、同じ位置にある相手の候補を有限個に絞れるなら、順序同型を計算できる -/
def candIso (ha : WO la) (hb : WO lb) {f : A → B} {g : B → A} (hf : ∀ {a a'}, la a a' → lb (f a) (f a'))
    (hg : ∀ {b b'}, lb b b' → la (g b) (g b')) {l : A → List B} {r : B → List A}
    (hl : ∀ {a b}, Same ha lb a b → b ∈ l a) (hr : ∀ {a b}, Same ha lb a b → a ∈ r b) : Iso la lb :=
  have S := same (lb := lb) ha
  let h := pos ha lb f l r
  have uniq {a a' b} (h1 : Same ha lb a b) (h2 : Same ha lb a' b) : a = a' := S.symm.uniq hb ha h1 h2
  have H (a : A) : Same ha lb a (h a) := by
    induction a using ha.wf.induction with
    | h a ih =>
      refine S.stable fun no => S.total ha hb hf a fun ⟨b, h1, h2⟩ => no ?_
      have used {c} : (!(r c).any fun a' => if _ : la a' a then h a' = c else false) = true ↔ ∀ a', a' ∈ r c → la a' a → h a' ≠ c := by
        simp only [Bool.not_eq_true', List.any_eq_false]
        refine forall_congr' fun a' => forall_congr' fun _ => ?_
        split
        · exact ⟨fun k _ e => k (decide_eq_true e), fun k e => k ‹_› (of_decide_eq_true e)⟩
        · exact ⟨fun _ k => absurd k ‹_›, fun _ => nofun⟩
      have e : h a = b := by
        show pos ha lb f l r a = b
        rw [pos, WellFounded.fix_eq]
        refine minOf_eq hb (hl h2) (used.2 fun a' _ k e => ha.irr a ?_) h1 fun c hc k => ?_
        · exact uniq h2 (e ▸ ih a' k) ▸ k
        · exact ((S _ _).1 h2).2 c k fun ⟨a', h3, h4⟩ => used.1 hc a' (hr h4) h3 (S.uniq ha hb (ih a' h3) h4)
      rw [e]; exact h2
  let k (b : B) := ((r b).find? fun a => h a = b).getD (g b)
  have K (b : B) : h (k b) = b := by
    refine Decidable.byContradiction fun no => S.symm.total hb ha hg b fun ⟨a, _, h1⟩ => no ?_
    have h1 : Same ha lb a b := h1
    have e := S.uniq ha hb (H a) h1
    show h (((r b).find? fun a => h a = b).getD (g b)) = b
    cases h2 : (r b).find? fun a => h a = b with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.1 h2 a (hr h1))
    | some c => exact of_decide_eq_true (List.find?_some (p := fun a => decide (h a = b)) h2)
  { to := h, inv := k, right := K
    left := fun a => uniq (H _) (by rw [K]; exact H a)
    lt := ⟨S.lt ha hb (H _) (H _), S.symm.lt hb ha (H _) (H _)⟩ }

end SideMushroom
