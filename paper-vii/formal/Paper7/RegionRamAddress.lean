import Paper7.RegionDemandLeaf
import Paper7.RegionTableLocal
/-! Bit-addressed regional outputs. Both public fields have logarithmic
width, including for the padded signed CRT result, and the interface
field consists of the original port bits in their original order. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def bound (U:ℕ):ℕ:=U+NativeIntegerCRT.width U+1
def width (x:Source) (v:Fin x.rows.length):ℕ:=NativeIntegerCRT.width (x.region v).budget+1
def arity (x:Source) (v:Fin x.rows.length):ℕ:=(x.region v).ports
def byte (U v j:ℕ) (pins:Word):Word:=
  true::(Tables.field (bound U).size v++Tables.field (bound U).size j++pins)

def bits (q:Demand.Query):Interface (arity q.x) ⟨q.v,q.live⟩:=
  fun i=>q.pins[i.val]'(q.fits.symm ▸ i.isLt)

theorem spelling (q:Demand.Query):List.ofFn (bits q)=q.pins:=by
  apply List.ext_getElem (by rw [List.length_ofFn];exact q.fits.symm)
  intro i h k;simp [bits]

theorem coordinates (q:Demand.Query) (j:ℕ):Tables.address (bound q.x.limit) ⟨q.v,q.live⟩ (bits q) j=
    byte q.x.limit q.v j q.pins:=by rw [Tables.address,byte,spelling]

theorem digit_count (n:ℕ):n.size=Nat.clog 2 (n+1):=by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide:1<2) (n+1))
  · exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_size_self n)

theorem byte_cells (q:Demand.Query) (j:ℕ):2^(byte q.x.limit q.v j q.pins).length≤
    8*(bound q.x.limit+1)^2*2^(q.x.region q.v).ports:=by
  rw [←coordinates];exact Tables.address_cells ..

theorem byte_price (q:Demand.Query) (j:ℕ):Tables.price (byte q.x.limit q.v j q.pins)=
    2*(1+2*(bound q.x.limit).size+(q.x.region q.v).ports)+1:=by
  rw [←coordinates];exact Tables.price_at ..

theorem bit_count (q:Demand.Query) (f:q.x.Values):
    (f q.v (Source.number q.pins)).file.length=width q.x ⟨q.v,q.live⟩:=by
  simp only [Cell.file,NativeCRTIntegerFile.file,List.length_cons,NativeCRTMergeFile.padded,
    List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero,width]

theorem width_le (x:Source) (v:Fin x.rows.length):width x v≤bound x.limit:=by
  have h:=x.region_budget v.isLt
  have mono:NativeIntegerCRT.width (x.region v).budget≤NativeIntegerCRT.width x.limit:=by
    unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap;gcongr
  unfold width bound;omega

def capTerm:Term 1:=
  let u:=Term.var 0;let a:=u.plus (.constant 2);let b:=((Term.constant 16).times (a.times a)).plus (.constant 1)
  u.plus (((b.times b).plus (.constant 1)).plus (.constant 1))

theorem bound_file {α:Type} {src:α→Word} (n:α→ℕ) (size_:Prints src (fun x=>tally (n x))):
    Prints src (fun x=>tally (bound (n x))):=by
  have p:=term src (by decide:1≤252) (fun x=>![n x]) (fun i=>Fin.cases size_ (fun i=>i.elim0) i) capTerm
  apply p.congr;intro x
  simp only [capTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,Matrix.cons_val_zero,bound,NativeIntegerCRT.width,
    NormalBarrier.Isolation.cap,pow_two];congr 1

theorem byte_file {α:Type} {src:α→Word} (U v j:α→ℕ) (pins:α→Word)
    (vfit:∀x,v x≤bound (U x)) (jfit:∀x,j x≤bound (U x))
    (u:Prints src (fun x=>tally (U x))) (name:Prints src (fun x=>tally (v x)))
    (index_:Prints src (fun x=>tally (j x))) (input:Prints src pins):
    Prints src (fun x=>byte (U x) (v x) (j x) (pins x)):=by
  have cap:=bound_file U u
  have size_:Prints src (fun x=>tally (bound (U x)).size):=by
    have log_:=NativePublicNumbers.logarithm_from src (fun x=>bound (U x)+1) (fun _=>Nat.succ_pos _) cap.successor
    exact log_.congr (fun x=>congrArg tally (digit_count _).symm)
  have vfile:=NativePublicNumbers.binary_from src (fun x=>(bound (U x)).size) v
    (fun x=>(vfit x).trans_lt (Nat.lt_size_self _)) size_ name
  have jfile:=NativePublicNumbers.binary_from src (fun x=>(bound (U x)).size) j
    (fun x=>(jfit x).trans_lt (Nat.lt_size_self _)) size_ index_
  exact ((vfile.append jfile).append input).tag true

theorem bound_polynomial:PolyBound bound:=by
  have n:=PolyBound.identity;have one:=PolyBound.constant 1
  have c:PolyBound NormalBarrier.Isolation.cap:=(PolyBound.constant 16).mul ((n.add (PolyBound.constant 2)).pow 2)
  exact (n.add (((c.add one).pow 2).add one)).add one

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.byte_file
#print axioms Paper7.RegionHierarchy.Deployment.Ram.byte_cells
