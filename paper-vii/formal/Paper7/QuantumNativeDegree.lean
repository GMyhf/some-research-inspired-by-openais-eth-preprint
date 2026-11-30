import Paper7.QuantumNativeNetwork

/-! Bound the cardinalities of the actual incidence fibres in the
D6a graph. Every incident numbered edge injects into a concrete
set of at most four gate addresses or two segment addresses. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit
open scoped Classical
def address:End→Finset ℕ | .boundary _=>∅ | .port p=>{p}
def terminals (left:Bool) (u:Tensor):Finset ℕ:=match left,u with
  | true,.gate r _=>Finset.Ico (4*r) (4*r+4)
  | false,.segment a b _=>address a∪address b
  | _,_=>∅
theorem hit_ (e:ℕ) (x:End):0<hit e x ↔ e∈address x:=by cases x <;>simp [hit,address];split_ifs <;>simp_all
theorem points (left:Bool) (u:Tensor) (e:ℕ):0<half left e u ↔ e∈terminals left u:=by
  cases left <;>cases u with
  | segment a b m=>
    first
    | change 0<hit e a+hit e b ↔ e∈address a∪address b
      rw [Finset.mem_union,←hit_,←hit_];omega
    | simp [half,gateCount,terminals]
  | gate r g=>
    first
    | change 0<gateCount e (.gate r g) ↔ e∈Finset.Ico (4*r) (4*r+4)
      rw [gate_cell,Finset.mem_Ico];split_ifs <;>omega
    | simp [half,segmentCount,terminals]
theorem count_address (x:End):(address x).card≤1:=by cases x <;>simp [address]
theorem cardinal (left:Bool) (u:Tensor):(terminals left u).card≤(if left then 4 else 2):=by
  cases left <;>cases u with
  | segment a b m=>
    first
    | change (address a∪address b).card≤2
      exact (Finset.card_union_le ..).trans ((Nat.add_le_add (count_address a) (count_address b)))
    | simp [terminals]
  | gate r g=>simp [terminals]
theorem actual_degree (gs:List (Gate n)) (x y:Basis n) (left:Bool) (i:Fin (list_ gs x y).length):
    Fintype.card {e:Fin (4*stages gs)//endpoint gs x y left e=i}≤(if left then 4 else 2):=by
  let t:=(list_ gs x y)[i.val]
  let f:{e:Fin (4*stages gs)//endpoint gs x y left e=i}→↥(terminals left t):=fun e=>
    ⟨e.val.val,(points left t _).mp ((located gs x y left e.val i).mp e.property)⟩
  have inj:Function.Injective f:=by intro a b h;apply Subtype.ext;apply Fin.ext;exact congrArg Subtype.val h
  exact (Fintype.card_le_of_injective f inj).trans ((Fintype.card_coe _).le.trans (cardinal left t))
#print axioms actual_degree
end Paper7.QuantumNetwork
end
