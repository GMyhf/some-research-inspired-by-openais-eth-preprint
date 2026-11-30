import Paper7.RegionHierarchyOriginalPath

/-! A critical prefix for the original individually linked Housing machine.
At each invocation maximize over the calls made on its actual full address.
The occurrence index and its physical entry/return ticks are recovered by
following the continuation selected by each earlier reply. -/
namespace Paper7.RegionHierarchy.ActualCriticalPath

open ReductionCalls WordSimulation.MultiTape
variable {n : ℕ} {D : Diagram n} {a : Fin n → ℕ} {S : Type} (P : Code D a S)

abbrev Body (v : Fin n) := Plan S (Request D a v) (List Bool) (List Bool)

inductive Visits : (v : Fin n) → Interface a v → Fin n → List (Fin n) → Prop where
  | stop (v x) : Visits v x v [v]
  | next {v x last xs} (r : Request D a v) (issued : r ∈ queries P.answer (P.body v x))
      (tail : Visits r.dst r.bits last xs) : Visits v x last (v :: xs)

theorem Visits.allowed {v x e xs} (p : Visits P v x e xs) : Prefix D v e xs := by
  induction p with
  | stop => exact .stop _
  | next r _ _ ih => exact .descend r.edge ih

theorem time {height slope : Fin n → ℕ}
    (local_ : ∀ v x, P.own v x ≤ 2 ^ slope v * (1 + 2 ^ height v))
    (visits : ∀ v x, (queries P.answer (P.body v x)).length ≤ 2 ^ slope v)
    (v : Fin n) (x : Interface a v) :
    ∃ e xs, Visits P v x e xs ∧
      P.fee v x ≤ 2 ^ exponent (fun i => slope i + 2) height e xs := by
  generalize station : v.val = j
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih =>
    let qs := queries P.answer (P.body v x)
    let price := fun r : Request D a v => P.fee r.dst r.bits
    let high := largest price qs
    have all_ : P.fee v x ≤ 2 ^ slope v * (1 + 2 ^ height v + high) := by
      have total := bounded_sum qs price high (fun r hr => largest_dominates price hr)
      have count := Nat.mul_le_mul_right high (visits v x)
      conv_lhs => rw [Code.fee]
      change P.own v x + (qs.map price).sum ≤ _
      rw [Nat.mul_add]
      exact Nat.add_le_add (local_ v x) (total.trans count)
    have positive := Nat.two_pow_pos (height v)
    by_cases leaf : high ≤ 2 ^ height v
    · have sum : 1 + 2 ^ height v + high ≤ 4 * 2 ^ height v := by omega
      refine ⟨v, [v], .stop v x, ?_⟩
      simpa only [exponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] using all_.trans ((Nat.mul_le_mul_left _ sum).trans_eq (local_leaf ..))
    · obtain ⟨r, mem, belongs⟩ := largest_attained price qs (show 0 < high by omega)
      have eq : P.fee r.dst r.bits = high := belongs
      obtain ⟨e, xs, sub, subcost⟩ :=
        ih r.dst.val (station ▸ D.earlier v r.dst r.edge) r.dst r.bits rfl
      let E := exponent (fun i => slope i + 2) height e xs
      have small : 1 + 2 ^ height v + high ≤ 4 * P.fee r.dst r.bits := by omega
      have step_ : P.fee v x ≤ 2 ^ slope v * (4 * 2 ^ E) :=
        all_.trans (Nat.mul_le_mul_left _ (small.trans (Nat.mul_le_mul_left _ subcost)))
      refine ⟨e, v :: xs, .next r mem sub, step_.trans_eq ?_⟩
      rw [local_leaf]
      congr 1
      change (height e + (xs.map _).sum) + (slope v + 2) = height e + ((slope v + 2) + (xs.map _).sum)
      omega

theorem rate (U : ℕ) (c : ℝ) (edges deg height : Fin n → ℕ) (large : 2 ≤ U) (pos : 0 ≤ c)
    (base : ∀ v x, (P.own v x : ℝ) ≤ (2:ℝ) ^ sourceToll U c edges deg v * (1 + (2:ℝ) ^ height v))
    (calls : ∀ v x, ((queries P.answer (P.body v x)).length : ℝ) ≤ (2:ℝ) ^ sourceToll U c edges deg v)
    (v : Fin n) (x : Interface a v) :
    ∃ e xs, Visits P v x e xs ∧
      (P.fee v x : ℝ) ≤ (2:ℝ) ^ ((height e:ℝ) + c * (xs.map (fun i => CircuitBlocks.fee (edges i) (deg i))).sum +
        (c+3) * xs.length * Real.logb 2 U) := by
  let s := ceilingToll U c edges deg
  have own (i : Fin n) (y : Interface a i) : P.own i y ≤ 2 ^ s i * (1 + 2 ^ height i) := by
    have bound := (base i y).trans (mul_le_mul_of_nonneg_right (rounded U c edges deg i)
      (show 0 ≤ 1 + (2:ℝ)^height i by positivity))
    exact_mod_cast bound
  have count (i : Fin n) (y : Interface a i) :
      (queries P.answer (P.body i y)).length ≤ 2 ^ s i := by
    exact_mod_cast (calls i y).trans (rounded U c edges deg i)
  obtain ⟨e, xs, path, h⟩ := time P own count v x
  have cast : (P.fee v x : ℝ) ≤ (2:ℝ) ^ exponent (fun i => s i + 2) height e xs := by exact_mod_cast h
  rw [← Real.rpow_natCast] at cast
  refine ⟨e, xs, path, cast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  rw [exponent, Nat.cast_add]
  have cap := toll_sum U c edges deg large pos xs
  dsimp [s]
  linarith only [cap]

/-- Offset of the call transition, counting prior child evaluations and their two control steps. -/
def offset {v : Fin n} : Body (D:=D) (a:=a) (S:=S) v → ℕ → ℕ
  | .done _ _, _ => 0
  | .localStep _ rest, i => offset rest i + 1
  | .call _ _ _, 0 => 0
  | .call _ first resume, i+1 => (1 + P.fee first.dst first.bits + 1) + offset (resume (P.answer first)) i

theorem offset_strict {v : Fin n} (r : Body (D:=D) (a:=a) (S:=S) v) (i j : ℕ)
    (before : i < j) (exists_ : j < (queries P.answer r).length) :
    offset P r i < offset P r j := by
  induction r generalizing i j with
  | done st value => simp [queries] at exists_
  | localStep st rest ih =>
    exact Nat.add_lt_add_right (ih i j before exists_) 1
  | call st first resume ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change 0 < (1 + P.fee first.dst first.bits + 1) + _
        omega
      | succ i =>
        have fits : j < (queries P.answer (resume (P.answer first))).length := by
          simpa only [queries, List.length_cons, Nat.succ_lt_succ_iff] using exists_
        exact Nat.add_lt_add_left (ih (P.answer first) i j (by omega) fits) _

theorem duplicate_fee {v : Fin n} (r : Request D a v) (st : S) :
    let body : Body (D:=D) (a:=a) (S:=S) v :=
      .call st r (fun _ => .call st r (fun _ => .done st []))
    queries P.answer body = [r,r] ∧ offset P body 0 = 0 ∧
      offset P body 1 = 1 + P.fee r.dst r.bits + 1 ∧
      ticks P body = 2 * P.fee r.dst r.bits + 4 := by
  dsimp only
  simp [queries, offset, ticks, localWork]
  omega

variable {q k B : ℕ} {C : Type} {M : Machine q k B} (H : Housing P M C)

/-- For an occurrence in the adaptively generated query list, the ordinal
and source step belong to that very occurrence, even with repeated keys. -/
theorem locateAt (linked : ∀ v x ctx, H.Linked v x ctx (P.body v x))
    (v : Fin n) (x : Interface a v) (ctx : C) (r : Body (D:=D) (a:=a) (S:=S) v)
    (ok : H.Linked v x ctx r) (key : Request D a v) (idx : ℕ)
    (issued : (queries P.answer r)[idx]? = some key) :
    ∃ (pre : ℕ) (st : S), run M (H.pack ctx (start r)) pre = H.pack ctx st ∧
      step M (H.pack ctx st) = H.start_ key.dst key.bits (H.push v x ctx st key) ∧
      pre + 1 + P.fee key.dst key.bits + 1 ≤ ticks P r ∧ pre = offset P r idx := by
  induction r generalizing idx with
  | done st value => simp [queries] at issued
  | localStep st next ih =>
    obtain ⟨_, forward, valid⟩ := ok
    obtain ⟨u, site, before, enter, room, atTick⟩ := ih valid idx issued
    refine ⟨u + 1, site, ?_, enter, ?_, congrArg (· + 1) atTick⟩
    · change run M (H.pack ctx st) (u+1) = _
      rw [run_front, forward, before]
    · have tick : ticks P (Plan.localStep st next) = ticks P next + 1 := by
        simp only [ticks, localWork, queries]
        omega
      rw [tick]
      omega
  | call st first cont ih =>
    obtain ⟨_, _, enterFirst, leaveFirst, valid⟩ := ok
    let tail := cont (P.answer first)
    have tick : ticks P (Plan.call st first cont) = 1 + P.fee first.dst first.bits + 1 + ticks P tail := by
      simp only [ticks, localWork, queries, List.length_cons, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.mul_one, tail]
      omega
    cases idx with
    | zero =>
      have same : first = key := Option.some.inj issued
      subst key
      exact ⟨0, st, rfl, enterFirst, by rw [tick]; omega, rfl⟩
    | succ i =>
      obtain ⟨u, site, before, enter, room, atTick⟩ := ih (P.answer first) valid i issued
      let child := P.fee first.dst first.bits
      have calls := (H.run linked first.dst first.bits (H.push v x ctx st first)).final_
      have reached :
          run M (H.pack ctx st) (1 + child + 1) = H.pack ctx (start tail) := by
        rw [Sequential.run_add, Sequential.run_add]
        change step M (run M (step M (H.pack ctx st)) child) = _
        rw [enterFirst, calls, leaveFirst]
      refine ⟨(1+child+1) + u, site, ?_, enter, ?_, congrArg ((1+child+1) + ·) atTick⟩
      · change run M (H.pack ctx st) ((1+child+1)+u) = _
        rw [Sequential.run_add, reached, before]
      · rw [tick]
        dsimp [child]
        change u + 1 + P.fee key.dst key.bits + 1 ≤ ticks P tail at room
        omega

/-- Each edge is an actual single transition in the root run, carrying the
full request, followed by the exact complete child interval within its parent. -/
inductive OnRun (initial : Config q k B) :
    (v : Fin n) → Interface a v → C → ℕ → Fin n → List (Fin n) → Prop where
  | stop {v x ctx begin_} (atEntry : run M initial begin_ = H.start_ v x ctx) :
      OnRun initial v x ctx begin_ v [v]
  | call {v x ctx begin_ e xs} (r : Request D a v) (idx pre : ℕ) (st : S)
      (ordinal : (queries P.answer (P.body v x))[idx]? = some r)
      (position : pre = offset P (P.body v x) idx)
      (atEntry : run M initial begin_ = H.start_ v x ctx)
      (before : run M initial (begin_ + pre) = H.pack ctx st)
      (transition : step M (H.pack ctx st) = H.start_ r.dst r.bits (H.push v x ctx st r))
      (returned : run M initial (begin_ + pre + 1 + P.fee r.dst r.bits) =
        H.end_ r.dst r.bits (H.push v x ctx st r))
      (inside : pre + 1 + P.fee r.dst r.bits + 1 ≤ P.fee v x)
      (tail : OnRun initial r.dst r.bits (H.push v x ctx st r) (begin_ + pre + 1) e xs) :
      OnRun initial v x ctx begin_ e (v :: xs)

theorem Visits.onRun {v x e xs} (path : Visits P v x e xs)
    (linked : ∀ u y c, H.Linked u y c (P.body u y))
    (initial : Config q k B) (ctx : C) (begin_ : ℕ)
    (started : run M initial begin_ = H.start_ v x ctx) :
    OnRun P H initial v x ctx begin_ e xs := by
  induction path generalizing ctx begin_ with
  | stop => exact .stop started
  | @next v x e xs req issued sub ih =>
    obtain ⟨i, ordinal⟩ := List.getElem?_of_mem issued
    obtain ⟨pre, st, site, enter, inside, position⟩ :=
      locateAt P H linked v x ctx (P.body v x) (linked v x ctx) req i ordinal
    have before : run M initial (begin_ + pre) = H.pack ctx st := by
      rw [Sequential.run_add, started]
      exact site
    have child : run M initial (begin_ + pre + 1) =
        H.start_ req.dst req.bits (H.push v x ctx st req) := by
      change step M (run M initial (begin_ + pre)) = _
      rw [before, enter]
    have back := (H.run linked req.dst req.bits (H.push v x ctx st req)).final_
    have returned : run M initial (begin_ + pre + 1 + P.fee req.dst req.bits) =
        H.end_ req.dst req.bits (H.push v x ctx st req) := by
      rw [Sequential.run_add, child]
      exact back
    have clock : P.fee v x = ticks P (P.body v x) := by
      conv_lhs => rw [Code.fee]
      rfl
    exact .call req i pre st ordinal position started before enter returned (clock ▸ inside)
      (ih _ _ child)

/-- The actual index, frame times and original numerical exponent on one
specified run of the Housing deployment. No call or prefix is supplied. -/
theorem housing (U : ℕ) (c : ℝ) (edges deg height : Fin n → ℕ)
    (large : 2 ≤ U) (card : n ≤ U) (pos : 0 ≤ c)
    (base : ∀ v x, (P.own v x : ℝ) ≤ (2:ℝ)^sourceToll U c edges deg v * (1 + (2:ℝ)^height v))
    (calls : ∀ v x, ((queries P.answer (P.body v x)).length : ℝ) ≤ (2:ℝ)^sourceToll U c edges deg v)
    (d : ℕ) (frame : ∀ v x, H.frame v x ≤ U^d) (linked : ∀ v x ctx, H.Linked v x ctx (P.body v x))
    (specified : (v : Fin n) → Interface a v → List Bool)
    (law : ∀ v x, result (fun r : Request D a v => specified r.dst r.bits) (P.body v x) = specified v x)
    (readout : Config q k B → List Bool) (v : Fin n) (x : Interface a v) (ctx : C)
    (zero : H.base ctx = 0) (output : readout (H.end_ v x ctx) = result P.answer (P.body v x))
    (halt : M.table[code (read (H.end_ v x ctx))] = none) :
    let start_ := H.start_ v x ctx
    let t := P.fee v x
    ∃ e xs, OnRun P H start_ v x ctx 0 e xs ∧ Prefix D v e xs ∧ xs.length ≤ U ∧
      (t:ℝ) ≤ (2:ℝ)^((height e:ℝ) + c * (xs.map (fun i => CircuitBlocks.fee (edges i) (deg i))).sum +
        (c+3)*xs.length*Real.logb 2 U) ∧
      (∀ u ≤ t, Inside (U^(d+1)) (run M start_ u)) ∧
      M.table[code (read (run M start_ t))] = none ∧ readout (run M start_ t) = specified v x := by
  obtain ⟨e, xs, selected, short⟩ := rate P U c edges deg height large pos base calls v x
  have path := selected.allowed P
  have trace := selected.onRun P H linked (H.start_ v x ctx) ctx 0 rfl
  have executed := H.run linked v x ctx
  have space : H.base ctx + P.space H.frame v x ≤ U^(d+1) := by
    rw [zero, Nat.zero_add, pow_succ, Nat.mul_comm]
    exact (P.stack_bound H.frame (U^d) frame v x).trans (Nat.mul_le_mul_right _ (v.isLt.trans_le card))
  exact ⟨e, xs, trace, path, path.depth.trans (v.isLt.trans_le card), short, (executed.weaken space).all_,
    executed.final_ ▸ halt, by rw [executed.final_, output, ← P.formula, P.correct specified law]⟩

end Paper7.RegionHierarchy.ActualCriticalPath

#print axioms Paper7.RegionHierarchy.ActualCriticalPath.Visits
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.Visits.allowed
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.time
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.rate
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.offset
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.offset_strict
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.duplicate_fee
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.locateAt
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.OnRun
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.Visits.onRun
#print axioms Paper7.RegionHierarchy.ActualCriticalPath.housing
