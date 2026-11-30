import Paper7.CircuitBlocksSparseCSPRead

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Reader
open Boundary Boundary.Source Boundary.BlockEntry
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages.Relativized

def scopePlan (I W U K J O D R S : Term k) : Plan k :=
  times I (.bit (rawCell O.up K.up (W.up.plus index) J.up) (arg W.up U.up D.up R.up S.up index))

def value (x : Shape) (j : Fin x.v) (Y : Fin (arity x.owners x.program (x.predicateBlock j))→Bool) (i : Fin x.w) : Bool :=
  if h:i∈x.scope j then Y (portOrder x.owners x.program _ (x.pin j ⟨i,h⟩)) else false

theorem full_scope (x : Shape) (j : Fin x.v) (Y : Fin (arity x.owners x.program (x.predicateBlock j))→Bool) :
    x.ordered j (fun q=>Y (portOrder x.owners x.program _ q))=(x.scope j).map (value x j Y) := by
  rw [Shape.ordered,←List.attach_map_val (l:=x.scope j) (f:=value x j Y)]
  exact List.map_congr_left (fun i _ => by simp [value,i.property])

theorem retained {α β : Type} (p : α→Bool) (f : α→β) (l : List α) :
    l.flatMap (fun i=>if p i then [f i] else [])=(l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons i rest ih => cases e:p i <;> simp [e,ih]

theorem spelled (I W U K J O D R S : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (cap steps : ℕ)
    (x : Shape) (j : Fin x.v) (Y : Fin (arity x.owners x.program (x.predicateBlock j))→Bool)
    (ii:I.eval v=x.I) (w_:W.eval v=x.w) (u_:U.eval v=x.w+x.g) (k_:K.eval v=x.b) (j_:J.eval v=j.val)
    (enough : x.I≤steps) (os:O.eval v+(x.w+x.g)*x.b≤cap)
    (ds:D.eval v+x.g*(x.w+x.g)≤cap) (rs:R.eval v+(x.w+x.g+1)*(x.w+x.g+1)≤cap) (ss:S.eval v+(x.w+x.g+1)≤cap)
    (owners:Board m (O.eval v) (x.w+x.g) x.b (realOwner x.owners))
    (deps:Board m (D.eval v) x.g (x.w+x.g) (valueAt x.program))
    (rank:RankBoard m (R.eval v) (x.w+x.g) (marks x.owners x.program (x.predicateBlock j)))
    (bits_:∀n,m (S.eval v+n.val:ℕ)=Y n) :
    text_ steps m cap (scopePlan I W U K J O D R S) v=x.ordered j (fun q=>Y (portOrder x.owners x.program _ q)) := by
  classical
  let select:=fun r:Fin x.I=>decide (x.predicate r=j)
  let output:=fun r:Fin x.I=>value x j Y (x.name r)
  rw [scopePlan,repeat_ _ _ _ _ _ _ (ii ▸ enough),ii,←List.map_coe_finRange,List.flatMap_map,full_scope]
  change _=(((List.finRange x.I).filter select).map x.name).map (value x j Y)
  rw [List.map_map]
  change _=((List.finRange x.I).filter select).map output
  rw [←retained]
  apply List.flatMap_congr
  intro r _
  let t:=extend v r.val
  let region:=r.castAdd (x.v+1)
  have readOwner : realOwner x.owners (x.w+r.val) j.val=select r := by
    have set_:=name_at x.owners (.inr region)
    change ownerName x.owners (x.w+r.val)=(x.owners.gate region).val at set_
    change decide (ownerName x.owners (x.w+r.val)=j.val)=decide (x.predicate r=j)
    rw [set_]
    simp [region,Shape.owners,r.isLt,Shape.predicateBlock,Fin.ext_iff]
  have target : (W.up.plus index).eval t=x.w+r.val := by
    change W.up.eval t+index.eval t=_;simp only [t,Term.lifted,index_value,w_]
  have enable : (rawCell O.up K.up (W.up.plus index) J.up).holds t m cap ↔ x.predicate r=j := by
    have h:=raw_cell O.up K.up (W.up.plus index) J.up t m cap (x.w+x.g) (realOwner x.owners)
    simp only [t,Term.lifted,target,k_,j_] at h
    exact (h (by dsimp [Shape.g];omega) (x.predicateBlock j).isLt os owners).trans (by rw [readOwner];simp [select])
  change (if (rawCell O.up K.up (W.up.plus index) J.up).holds t m cap then
    [decide ((arg W.up U.up D.up R.up S.up index).holds t m cap)] else [])=if select r then [output r] else []
  by_cases same : x.predicate r=j
  · have ins : x.name r∈x.scope j := (mem_scope x j _).mpr ⟨r,rfl,same⟩
    have get:=picked W.up U.up D.up R.up S.up index t m cap x j Y r same
      ((Term.lifted ..).trans w_) ((Term.lifted ..).trans u_) (index_value ..)
      (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by rwa [Term.lifted])
      (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by simpa only [t,Term.lifted] using bits_)
    rw [if_pos (enable.mpr same),if_pos (by simpa [select] using same)]
    change [_]=[if h:x.name r∈x.scope j then Y (portOrder x.owners x.program _ (x.pin j ⟨x.name r,h⟩)) else false]
    rw [dif_pos ins];apply congrArg (fun b : Bool=>[b]);exact Bool.eq_iff_iff.mpr (by simpa using get)
  · rw [if_neg (fun h=>same (enable.mp h)),if_neg (by simpa [select] using same)]

end Paper7.CircuitBlocks.SparseCSP.Reader
#print axioms Paper7.CircuitBlocks.SparseCSP.Reader.spelled
