import Paper7.DNNFExplicitNativeCommonRows
import Paper7.DNNFExplicitNativeSourceCost

/-! Parse the complete self-describing layout file. The parser first
reads the original clauses, obtains the full row count from their
actual arities, then reads every binary field and recovers both
physical addresses and the common sign bit. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
open NativeLayout DefinitionalCNF CircuitEncoding.Code
open PermissionDiagonalOrder PermissionIndexedFile
open PermissionBareSegmentAddress PermissionBarePortLookup

def words (w:ℕ):ℕ→List Bool→Option (List ℕ×List Bool)
  | 0,raw=>some ([],raw)
  | n+1,raw=>do
    let h←readNumber w raw
    let t←words w n h.2
    return (h.1::t.1,t.2)

theorem read_words (w:ℕ) (xs:List ℕ) (rest:List Bool) (fit:∀x∈xs,x<2^w):
    words w xs.length (xs.flatMap (field w)++rest)=some (xs,rest):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,words,read_field _ _ (fit x List.mem_cons_self)]
    simp only [bind,Option.bind_some,ih (fun x hx=>fit x (List.mem_cons_of_mem _ hx)),pure]

def addressCount {n:ℕ} (F:CNF (Fin n)):ℕ:=PermissionUniversalSchedule.mass (PermissionUniversalLinearSize.exp (n+F.length) (2*total F))
def fieldSize {n:ℕ} (F:CNF (Fin n)):ℕ:=2*(PermissionIndexedFile.width n F.length+extra)+1
def unpack (M r:ℕ):ℕ×ℕ×ℕ:=(r/2/M,r/2%M,r%2)
def parse (raw:List Bool):Option (Pack×List (ℕ×ℕ×ℕ)):=do
  let h←PermissionIndexedFile.parse raw
  let M:=addressCount h.1.2
  let t←words (fieldSize h.1.2) M h.2
  if t.2=[] then return (h.1,t.1.map (unpack M)) else none

variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
theorem measures:addressCount (source N z)=4*S N ∧ fieldSize (source N z)=charge N:=by
  have s:(N*N)+(source N z).length=sites N:=by
    simpa only [PermissionExposedGeometry.s,Fintype.card_fin] using site_rows N z
  have m:total (source N z)=wires N:=file_wires N z
  have wf:PermissionIndexedFile.width (N*N) (source N z).length=PinnedFile.digits N:=by
    rw [show source N z=PinnedFile.ordinary N z from typed_source ..];exact PinnedFile.source_size ..
  constructor
  · rw [addressCount,s,m];exact (records N).symm
  · rw [fieldSize,wf];rfl

noncomputable def expected (N:ℕ) [NeZero N] (r:ℕ):ℕ×ℕ×ℕ:=(hiddenValue N r,
  PermissionBarePortLookup.result (ExposedFile.physical N true) r,polarityValue N r)
include z in
theorem decodes (r:ℕ) (hi:r<4*S N):unpack (4*S N) (output N r)=expected N r:=by
  have b:=exposed N z r hi
  have bp:PermissionBarePortLookup.result (ExposedFile.physical N true) r<4*S N:=b.1.trans_eq
    ((WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Term.lifted ..).trans (sizes_ N z).1)
  have eq:=reverse (4*S N) (hiddenValue N r) _ _ bp (sides_fit N r hi).2
  exact Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)

theorem entire:parse (bytes N z)=some (⟨N*N,source N z⟩,(List.range (4*S N)).map (expected N)):=by
  let M:=4*S N;let w:=charge N;let xs:=(List.range M).map (output N)
  have fits_:∀x∈xs,x<2^w:=by
    intro x hx;obtain ⟨i,below,rfl⟩:=List.mem_map.mp hx
    exact (fits N z i (List.mem_range.mp below)).2.trans_eq (congrArg (2^·) (sizes_ N z).2.2)
  have raw:words w M (entries N)=some (xs,[]):=by
    have h:=read_words w xs [] fits_
    simpa only [xs,List.length_map,List.length_range,List.flatMap_map,Function.comp_def,List.append_nil,entries,PermissionBareRecordTable.fields,w,M] using h
  have vals:xs.map (unpack M)=(List.range M).map (expected N):=by
    rw [show xs=(List.range M).map (output N) from rfl,List.map_map]
    apply List.map_congr_left;intro i hi;exact decodes N z i (List.mem_range.mp hi)
  rw [parse,original];simp only [bind,Option.bind_some,(measures N z).1,(measures N z).2,show words (charge N) (4*S N) (entries N)=some (xs,[]) from raw,
    if_true,pure,Option.some.injEq,Prod.mk.injEq,true_and];exact vals

end Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.entire
