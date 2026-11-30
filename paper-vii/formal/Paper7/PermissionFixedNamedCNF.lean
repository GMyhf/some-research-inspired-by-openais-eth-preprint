import Paper7.PermissionFixedGateTableFile
import Paper7.PermissionFixedRecordPins
import Paper7.PermissionFixedPhaseDegree

/-! A single named formula on the complete original input and gate bank.
Only the signs of its final public singleton clauses are instance-specific. -/
namespace Paper7.PermissionFixedNamedCNF
open CircuitEncoding DefinitionalCNF SharedCircuit PermissionFixedGateNumbers PermissionFixedPhaseBytes
open PermissionFixedRecordPins PermissionDiagonalOrder
def public_ (g:ℕ) {w:ℕ} (bs:List Bool) (small:bs.length≤w):CNF (Wire (Fin w) g):=
  List.ofFn (fun j:Fin bs.length=>[(Sum.inl ⟨j.val,j.isLt.trans_le small⟩,bs[j])])
def gateRows (c:Circuit (Fin w)) (positive:0<w):CNF (Wire (Fin w) c.gates):=CircuitEncoding.formula (PermissionFixedBinaryRows.circuit (zeroInput positive) c)
def core (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):CNF (Fin (w+c.gates)):=
  rename finSumFinEquiv (gateRows c positive ++ public_ c.gates bs small)
theorem numbers (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):
    PermissionFixedPhaseBytes.number (core c positive bs small)=body_ w c.table 0++[[(Code.address c.output,true)]]++signs bs:=by
  have combine (F:CNF (Wire (Fin w) c.gates)):PermissionFixedPhaseBytes.number (rename finSumFinEquiv F)=rename (Fin.val∘finSumFinEquiv) F:=by
    simp [PermissionFixedPhaseBytes.number,rename,List.map_map,Function.comp_def]
  rw [core,combine,show ∀a b:CNF (Wire (Fin w) c.gates),rename (Fin.val∘finSumFinEquiv) (a++b)=
      rename (Fin.val∘finSumFinEquiv) a++rename (Fin.val∘finSumFinEquiv) b from fun _ _=>List.map_append]
  apply congrArg₂ List.append (mapped positive c)
  simp [rename,public_,signs,List.map_ofFn,Function.comp_def]
theorem rows (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):
    (core c positive bs small).length=4*c.gates+1+bs.length:=by
  have shape:=congrArg List.length (PermissionFixedBinaryRows.shape (zeroInput positive) c)
  simp only [List.length_map,List.length_append,List.length_replicate,List.length_singleton] at shape
  change (gateRows c positive).length = _ at shape
  simp only [core,rename,List.length_map,List.length_append,public_,List.length_ofFn,shape]
theorem mass (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):
    total (core c positive bs small)=12*c.gates+1+bs.length:=by
  let F:=core c positive bs small
  have keep:total (PermissionFixedPhaseBytes.number F)=total F:=by simp [PermissionFixedPhaseBytes.number,rename,total,List.map_map,Function.comp_def]
  change total F=_;rw [←keep,show PermissionFixedPhaseBytes.number F=_ from numbers c positive bs small]
  have add (A B:CNF ℕ):total (A++B)=total A+total B:=by simp [total]
  have last:total (signs bs)=bs.length:=by
    have eq:=PermissionFixedRecordPins.earlier bs bs.length le_rfl
    rw [show bs.length=(signs bs).length from (by simp [signs]),List.take_length] at eq
    simpa only [signs,List.length_ofFn] using eq
  rw [add,add,PermissionFixedGateScan.mass,last];rfl
theorem arity (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):∀D∈core c positive bs small,D.length≤3:=by
  intro D mem;obtain ⟨z,h,rfl⟩:=List.mem_map.mp mem;rw [List.length_map];rcases List.mem_append.mp h with hc|hp
  · exact (formula_size (PermissionFixedBinaryRows.circuit (zeroInput positive) c)).2.2 z hc
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp;exact (by decide:1≤3)
#print axioms numbers
#print axioms mass
end Paper7.PermissionFixedNamedCNF
