import CP131.StageInterfaceCounterexample

/-! One two-region adaptive program with a one-bit interface and a concrete
one-tape controller. A true reply stops, while a false reply invokes the
same complete address twice. The physical controller reads its tape bit. -/
namespace Paper7.RegionHierarchy.AdaptiveCriticalPathExample
open ReductionCalls WordSimulation.MultiTape ActualCriticalPath
open StageInterfaceCounterexample (dag)

abbrev arity (_ : Fin 2) : ℕ := 1
def address (b : Bool) : Interface arity (1 : Fin 2) := fun _ => b
inductive State
  | ask (b : Bool)
  | again (b : Bool)
  | leaf (b : Bool)
  | finish (b : Bool)

def key (v : Fin 2) (h : v = 1) (x : Interface arity v) : Request dag arity v :=
  ⟨0, by simp [StageInterfaceCounterexample.dag, h], x⟩

def adaptive : Code dag arity State where
  body v x := if h : v = 1 then
    let r := key v h x
    .call (.ask (x 0)) r (fun reply =>
      if reply = [true] then .done (.finish (x 0)) [x 0]
      else .call (.again (x 0)) r (fun _ => .done (.finish (x 0)) [x 0]))
    else .done (.leaf (x 0)) [x 0]

theorem leaf_reply (x : Interface arity (0 : Fin 2)) : adaptive.evaluate 0 x = [x 0] := by
  rw [adaptive.formula]
  rfl

theorem leaf_fee (x : Interface arity (0 : Fin 2)) : adaptive.fee 0 x = 0 := by
  conv_lhs => rw [Code.fee]
  rfl

theorem answer (b : Bool) : adaptive.answer (key 1 rfl (address b)) = [b] := leaf_reply _

theorem queries_true : queries adaptive.answer (adaptive.body 1 (address true)) =
    [key 1 rfl (address true)] := by
  change _ :: queries _ (if adaptive.answer (key 1 rfl (address true)) = [true] then _ else _) = _
  rw [answer, if_pos rfl]
  rfl

theorem queries_false : queries adaptive.answer (adaptive.body 1 (address false)) =
    [key 1 rfl (address false), key 1 rfl (address false)] := by
  change _ :: queries _ (if adaptive.answer (key 1 rfl (address false)) = [true] then _ else _) = _
  rw [answer, if_neg (by decide : [false] ≠ [true])]
  rfl

theorem fees : adaptive.fee 1 (address true) = 2 ∧ adaptive.fee 1 (address false) = 4 := by
  constructor
  · conv_lhs => rw [Code.fee]
    rw [queries_true]
    change localWork _ (if adaptive.answer (key 1 rfl (address true)) = [true] then _ else _) + _ + _ = _
    rw [answer, if_pos rfl]
    change 0 + 2 * 1 + (adaptive.fee 0 (address true) + 0) = 2
    rw [leaf_fee]
  · conv_lhs => rw [Code.fee]
    rw [queries_false]
    change localWork _ (if adaptive.answer (key 1 rfl (address false)) = [true] then _ else _) + _ + _ = _
    rw [answer, if_neg (by decide : [false] ≠ [true])]
    change 0 + 2 * 2 + (adaptive.fee 0 (address false) + (adaptive.fee 0 (address false) + 0)) = 4
    rw [leaf_fee]

def registers (tag : Fin 5) : Fin 5 → Bool := fun i => decide (i = tag)
def configuration (tag : Fin 5) (b : Bool) : Config 5 1 1 :=
  ⟨registers tag, fun _ => 0, fun _ z _ => if z = 0 then b else false⟩

def tagAfter (v : Query 5 1 1 → Bool) : Fin 5 :=
  if v (.inl 0) then 1
  else if v (.inl 1) then (if v (.inr (0,0)) then 4 else 2)
  else if v (.inl 2) then 3 else 4

def action (v : Query 5 1 1 → Bool) : Action 5 1 1 :=
  ⟨registers (tagAfter v), fun i h => v (.inr (i,h)), fun _ => 1⟩
def machine : Machine 5 1 1 :=
  ⟨Vector.ofFn (fun i => let v := decodeKey i
    if v (.inl 4) then none else some (action v))⟩

theorem one_step (tag : Fin 5) (b : Bool) (active : tag ≠ 4) :
    step machine (configuration tag b) = configuration (tagAfter (read (configuration tag b))) b := by
  have table : machine.table[code (read (configuration tag b))] = some (action (read (configuration tag b))) := by
    change (Vector.ofFn _)[(code (WordSimulation.MultiTape.read (configuration tag b))).val] = _
    rw [Vector.getElem_ofFn, decode_code]
    change (if decide ((4 : Fin 5) = tag) then none else some _) = some _
    simp [Ne.symm active]
  unfold step WordSimulation.MultiTape.result
  rw [table, Option.getD_some]
  apply congrArg₂ (fun h t => Config.mk (registers (tagAfter (read (configuration tag b)))) h t)
  · funext i
    rfl
  · funext i z h
    by_cases origin : z = 0 <;> simp [action, configuration, WordSimulation.MultiTape.read, origin]

def pack (second : Bool) : State → Config 5 1 1
  | .ask b => configuration 0 b
  | .again b => configuration 2 b
  | .leaf b => configuration (if second then 3 else 1) b
  | .finish b => configuration 4 b
def H : Housing adaptive machine Bool where
  pack := pack
  push _ _ _ st _ := match st with | .again _ => true | _ => false
  base _ := 0
  frame _ _ := 0

theorem inside (i : Fin 5) (b : Bool) : Inside 0 (configuration i b) := by
  intro j
  change -(0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0
  decide

theorem linked : ∀ v x ctx, H.Linked v x ctx (adaptive.body v x) := by
  intro v x ctx
  fin_cases v
  · change Inside 0 (configuration (if ctx then 3 else 1) (x 0))
    exact inside _ _
  · let r := key 1 rfl x
    have reply : adaptive.answer r = [x 0] := leaf_reply _
    change Inside 0 (configuration 0 (x 0)) ∧ 0 ≤ 0 ∧
      step machine (configuration 0 (x 0)) = configuration 1 (x 0) ∧
      step machine (configuration 1 (x 0)) = _ ∧ _
    refine ⟨inside _ _, le_rfl, (one_step 0 _ (by decide)), ?_⟩
    change step machine (configuration 1 (x 0)) = H.pack ctx (start (if adaptive.answer r = [true] then _ else _)) ∧
      H.Linked 1 x ctx (if adaptive.answer r = [true] then _ else _)
    rw [reply]
    cases hx : x 0 with
    | true =>
      rw [if_pos rfl]
      exact ⟨one_step 1 _ (by decide), inside _ _⟩
    | false =>
      rw [if_neg (by decide : [false] ≠ [true])]
      refine ⟨one_step 1 _ (by decide), inside _ _, le_rfl, ?_, ?_, inside _ _⟩
      · change step machine (configuration 2 false) = configuration 3 (x 0)
        rw [hx]
        exact one_step 2 _ (by decide)
      · change step machine (configuration 3 (x 0)) = configuration 4 false
        rw [hx]
        exact one_step 3 _ (by decide)

theorem first_and_second :
    let x := address false
    let init := H.start_ 1 x false
    run machine init 1 = configuration 1 false ∧
      run machine init 3 = configuration 3 false ∧
      run machine init 4 = H.end_ 1 x false := by
  dsimp only
  have a : step machine (configuration 0 false) = configuration 1 false := one_step 0 _ (by decide)
  have b : step machine (configuration 1 false) = configuration 2 false := one_step 1 _ (by decide)
  have c : step machine (configuration 2 false) = configuration 3 false := one_step 2 _ (by decide)
  have start_ : H.start_ 1 (address false) false = configuration 0 false := rfl
  have finish := (H.run linked 1 (address false) false).final_
  rw [fees.2] at finish
  exact ⟨start_ ▸ a, by rw [start_]; change step machine (step machine (step machine (configuration 0 false))) = _; rw [a,b,c],
    finish⟩

theorem early_stop :
    let x := address true
    let init := H.start_ 1 x false
    (queries adaptive.answer (adaptive.body 1 x))[1]? = none ∧
      run machine init 2 = H.end_ 1 x false := by
  dsimp only
  have finish := (H.run linked 1 (address true) false).final_
  rw [fees.1] at finish
  exact ⟨by rw [queries_true]; rfl, finish⟩

end Paper7.RegionHierarchy.AdaptiveCriticalPathExample

#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.adaptive
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.leaf_reply
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.leaf_fee
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.queries_true
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.queries_false
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.fees
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.machine
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.one_step
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.linked
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.first_and_second
#print axioms Paper7.RegionHierarchy.AdaptiveCriticalPathExample.early_stop
