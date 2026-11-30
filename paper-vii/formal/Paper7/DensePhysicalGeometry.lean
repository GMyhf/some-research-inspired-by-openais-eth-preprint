import Paper7.DenseLocalGeometry
import Paper7.NativeDfsPlacedNetwork

/-! Reconstruct both sides of each real packet in the original physical
slot order from the compact injective edge placement. Empty slots emit no
record, and the old edge number is recovered by scanning that placement. -/
noncomputable section
namespace Paper7.DenseCreation.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativePhysicalSlots NativePackets NativeDfsNetwork
open scoped BigOperators
attribute [local irreducible] Computes Prints

structure MapFile where
  a : ℕ
  B : ℕ
  m : ℕ
  active : 0<m
  edge : Locations a B m
  unique_ : Function.Injective edge

namespace MapFile
def dim (u : MapFile) : Fin 3→ℕ := ![u.m,u.B,2^u.a]
def named (u : MapFile) (e : Fin u.m) := pair (tally (u.edge e).1.val) (tally (u.edge e).2.val)
def raw (u : MapFile) := pair (tuple u.dim) (Records.serial (List.ofFn u.named))
def G (u : MapFile) := (fromEdges u.edge).layout
def old (u : MapFile) := (seats u.edge u.unique_).symm
def point (u : MapFile) (k : Fin u.B) (i : Fin (2^u.a)) :=
  ∑e : Fin u.m,if u.edge e=(k,i) then e.val else 0
def flag (u : MapFile) (k : Fin u.B) (i : Fin (2^u.a)) := occurs u.edge k i
def tok (u : MapFile) (k : Fin u.B) (i : Fin (2^u.a)) := pair (tally (u.point k i)) (tally i.val)
def each (u : MapFile) (k : Fin u.B) (i : Fin (2^u.a)) := if u.flag k i then Records.box (u.tok k i) else []
def geom (u : MapFile) (k : Fin u.B) : Geometry u.m u.m u.a :=
  ⟨u.G.rows k,u.G.cols k, fun i=>⟨u.old ⟨k,i⟩,u.G.rowSlot k i⟩,fun i=>⟨u.old ⟨k,i⟩,u.G.colSlot k i⟩⟩

theorem exact_point (u : MapFile) (k : Fin u.B) (j : Fin (u.G.rows k)) :
    u.point k (u.G.rowSlot k j) = (u.old ⟨k,j⟩).val := by
  have h : u.edge (u.old ⟨k,j⟩)=(k,u.G.rowSlot k j) := lookup u.edge u.unique_ k j
  have test (e : Fin u.m) : u.edge e=(k,u.G.rowSlot k j) ↔ e=u.old ⟨k,j⟩ := by
    rw [←h];exact u.unique_.eq_iff
  simp only [point,test,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem flags (u : MapFile) (k : Fin u.B) (i : Fin (2^u.a)) :
    0<(∑e : Fin u.m,if u.edge e=(k,i) then 1 else 0) ↔ u.flag k i=true := by
  rw [flag,occurs_iff]
  simp [Finset.Nonempty]

theorem flat (u : MapFile) (k : Fin u.B) :
    (List.ofFn (u.each k)).flatten = Records.serial (List.ofFn (fun j => ((u.geom k).r j).file)) := by
  let f := fun i : Fin (2^u.a) => Records.box (u.tok k i)
  have ff (l : List (Fin (2^u.a))) : l.flatMap (u.each k)=(l.filter (u.flag k)).flatMap f := by
    induction l with
    | nil => rfl
    | cons i is ih => cases h:u.flag k i <;> simp [each,h,ih,f]
  have vals : (fun j : Fin (u.G.rows k) => ((u.geom k).r j).file)=fun j=>u.tok k (physical (u.flag k) j) := by
    funext j;unfold tok;rw [show physical (u.flag k) j=u.G.rowSlot k j from rfl,exact_point];rfl
  rw [List.ofFn_eq_map,←List.flatMap_def,ff]
  apply Eq.trans _ (congrArg (fun b=>Records.serial (List.ofFn b)) vals).symm
  change _=Records.serial (List.ofFn (u.tok k ∘ (slots (u.flag k)).get))
  rw [←List.map_ofFn,List.ofFn_get]
  simp only [f,Records.serial,slots,List.flatMap_map]

theorem dfield (i : Fin 3) : N raw (fun u=>u.dim i) := (copy raw).computes.first.then_ (tuple_field dim i).computes
abbrev RowKey := Item MapFile.B
abbrev Seat := Item (fun r : RowKey => 2^r.1.a)
abbrev Query := Item (fun r : Seat => r.1.1.m)
def rowKey := key raw (n:=MapFile.B)
def seatKey := key rowKey (n:=fun r : RowKey=>2^r.1.a)
def queryKey := key seatKey (n:=fun r : Seat=>r.1.1.m)

theorem query_hit : Computes queryKey (fun z : Query => [decide (z.1.1.1.edge z.2=(z.1.1.2,z.1.2))]) := by
  let c := (copy queryKey).computes
  have record := ClausePrefix.Raw.getFin (fun z : Query=>z.1.1.1.named) Sigma.snd c.first.first.first.second c.second
  have a := equals record.first c.first.first.second
  have b := equals record.second c.first.second
  apply (Loops.choose a b (constant queryKey [false]).computes).congr
  intro z
  by_cases h:(z.1.1.1.edge z.2).1.val=z.1.1.2.val <;> simp [h,Prod.ext_iff,Fin.ext_iff]

theorem search (count_ : Bool) : N seatKey (fun z : Seat => ∑e : Fin z.1.1.m,
    if z.1.1.edge e=(z.1.2,z.2) then (if count_ then 1 else e.val) else 0) := by
  let c := (copy seatKey).computes
  have m_ : N seatKey (fun z : Seat=>z.1.1.m) := c.first.first.then_ ((dfield 0).reindex (fun z : Seat=>z.1.1))
  apply Labels.sumFin seatKey _ _ (fun z=>z.1.1.active) m_
  have idx : N queryKey (fun z : Query=>if count_ then 1 else z.2.val) := by cases count_ <;> first | exact (copy queryKey).computes.second | exact const queryKey 1
  exact (chooseN query_hit idx (const queryKey 0)).congr (fun z=>by simp only [decide_eq_true_eq])

theorem occupied_ : Computes seatKey (fun z : Seat => [z.1.1.flag z.1.2 z.2]) := by
  apply (lt_ (const seatKey 0) (search true)).congr
  intro z;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,if_true];exact flags ..

theorem one : Computes seatKey (fun z : Seat=>z.1.1.each z.1.2 z.2) := by
  have ep := (search false).both (copy seatKey).computes.second
  apply (Loops.choose occupied_ (Records.box_ ep) (constant seatKey []).computes).congr
  intro z;rfl

theorem packet : Computes rowKey (fun z : RowKey=>(z.1.geom z.2).file) := by
  have cap := (copy rowKey).computes.first.then_ ((dfield 2).reindex Sigma.fst)
  have bank := (Records.joined_ rowKey (fun z : RowKey=>2^z.1.a) (fun z i=>z.1.each z.2 i) cap one).congr
    (fun z=>flat z.1 z.2)
  have cnt := Labels.sumFin rowKey (fun z : RowKey=>2^z.1.a)
    (fun z i=>if z.1.flag z.2 i then 1 else 0) (fun _=>Nat.two_pow_pos _) cap
    (chooseN occupied_ (const seatKey 1) (const seatKey 0))
  have length_ : N rowKey (fun z : RowKey=>z.1.G.rows z.2) := by
    apply cnt.congr;intro z;apply congrArg tally
    change (∑i : Fin (2^z.1.a),if z.1.flag z.2 i then 1 else 0)=(slots (z.1.flag z.2)).length
    let f := z.1.flag z.2
    have counts (l : List (Fin (2^z.1.a))) : (l.map (fun j=>if f j then 1 else 0)).sum=(l.filter f).length := by
      induction l with
      | nil=>rfl
      | cons j js ih=>cases h:f j <;> simp [h,ih,Nat.add_comm]
    exact (Fin.sum_ofFn _).symm.trans ((congrArg List.sum (List.ofFn_eq_map ..)).trans (counts _))
  exact length_.both (length_.both (bank.both bank))

theorem output : Computes raw (fun u=>Records.serial (List.ofFn (fun k=>(u.geom k).file))) :=
  Records.table raw MapFile.B _ (dfield 1) packet

end MapFile
end Paper7.DenseCreation.Physical
#print axioms Paper7.DenseCreation.Physical.MapFile.output
