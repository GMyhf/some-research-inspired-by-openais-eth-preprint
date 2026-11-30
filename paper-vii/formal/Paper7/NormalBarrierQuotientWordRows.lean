import Paper7.NormalBarrierQuotientIndexedBit
import Paper7.NativeBinaryThresholdDigits

/-! Physical printers for individual coordinates, coordinate reversal and
a unary-indexed standard basis vector. Their work is polynomial in the
short source word, including when the coordinate space is empty. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WordRows
open QuadraticVerifier RankReduction.Tape
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream
open NativeDfsLeaf.MaskFile NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open PermissionBareRecordRelation CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

variable {α : Type}
open scoped Classical

def width : Term 1 := .var 0
def env (xs : Word) := fun _:Fin 1=>xs.length

theorem mapWord (f : Rel 2) (s : α→Word) (g : (x:α)→Fin (s x).length→Bool)
    (agree : ∀x (i:Fin (s x).length), f.holds (extend (env (s x)) i.val) (memory (s x)) ((s x).length+1) ↔ g x i=true) :
    Prints s (fun x=>List.ofFn (g x)) := by
  apply primitive _ _ (times width (put f));intro x
  let n:=(s x).length
  let m:=memory (s x)
  let v:=env (s x)
  change text_ (n+1) m (n+1) (times width (put f)) v=_
  rw [repeat_ _ _ _ _ _ _ (by change n≤n+1;omega)]
  change (List.range n).flatMap (fun i=>text_ (n+1) m (n+1) (put f) (extend v i))=_
  simp only [one_,←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [n]
  · intro j hj _
    have ij : j<n := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply determined
    simpa only [List.getElem_range,n,v,m] using agree x ⟨j,ij⟩

def backward : Rel 2 := .read ((width.up.minus (.constant 1)).minus index)

theorem reverse_file (s : α→Word) : Prints s (fun x=>(s x).reverse) := by
  let g := fun x (i:Fin (s x).length)=>(s x).get i.rev
  have go := mapWord backward s g (by
    intro x i
    have location : ((width.up.minus (.constant 1)).minus index).eval (extend (env (s x)) i.val)=i.rev.val := by
      change width.up.eval (extend (env (s x)) i.val)-1-index.eval (extend (env (s x)) i.val)=_
      rw [Term.lifted,index_value,Fin.val_rev];change (s x).length-1-i.val=(s x).length-(i.val+1);omega
    change (_ < (s x).length+1 ∧ memory (s x) _=true) ↔ _
    rw [location,and_iff_right (by have:=i.rev.isLt;omega),memory_at])
  apply go.congr;intro x
  apply List.ext_getElem
  · simp
  · intro j hj _
    simp only [List.getElem_ofFn,List.getElem_reverse,g,Fin.val_rev,List.get_eq_getElem]
    congr 1;omega

theorem reverse_vector {s : α→Word} {n:α→ℕ} {v : (x:α)→X (n x)}
    (bits : Prints s (fun x=>ShiftVector.bytes (v x))) :
    Prints s (fun x=>ShiftVector.bytes (WalshTape.Coordinates.reverse_ (n x) (v x))) := by
  apply (bits.then_ (reverse_file _)).congr
  intro x;apply List.ext_getElem
  · simp [ShiftVector.bytes]
  · intro j _ _;simp [ShiftVector.bytes,List.getElem_reverse,WalshTape.Coordinates.reverse_];congr 2;apply Fin.ext;rw [Fin.val_rev];change n x-1-j=n x-(j+1);omega

theorem address {s : α→Word} {k j : α→ℕ} (b : Prints s (fun x=>NativeDfsLeaf.MaskFile.mask (k x) (j x))) (fit : ∀x,j x<2^k x) :
    Prints s (fun x=>CircuitEncoding.Code.field (k x) (j x)) := by
  apply (b.then_ (reverse_file _)).congr;intro x
  unfold NativeDfsLeaf.MaskFile.mask CircuitEncoding.Code.field;rw [low_digits]
  apply List.ext_getElem
  · simp
  · intro z hz _
    have inside : z<k x := by simpa using hz
    simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    exact (UniversalGenerator.digits_bit (k x) (j x) (fit x) ⟨z,inside⟩).symm

theorem unit_file {s : α→Word} {w : α→ℕ} (i : (x:α)→Fin (w x))
    (dim_ : Prints s (fun x=>tally (w x))) (pos : Prints s (fun x=>tally (i x).val)) :
    Prints s (fun x=>ShiftVector.bytes (unit (i x))) := by
  let rest := fun x=>w x-((i x).val+1)
  have short := pos.successor
  have r : Prints s (fun x=>tally (rest x)) := ((dim_.both short).then_ (difference _ _)).congr (by intro x;simp [rest,tally])
  have first := (BinaryModulus.Physical.Slice.zeros pos).append (constant s [true])
  have full := first.append (BinaryModulus.Physical.Slice.zeros r)
  apply full.congr;intro x
  have low (h : ℕ) : NativeDfsLeaf.MaskFile.mask h 0=List.replicate h false := by
    rw [NativeDfsLeaf.MaskFile.mask,low_digits];simp
  simp only [low,ShiftVector.bytes]
  apply List.ext_getElem
  · simp [rest];have:= (i x).isLt;omega
  · intro j _ hj
    have jw : j<w x := by simpa using hj
    simp only [List.getElem_ofFn,unit]
    by_cases l:j<(i x).val
    · rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simpa using l),List.getElem_replicate]
      simp [show i x≠(⟨j,jw⟩:Fin (w x)) by intro eq_;exact (Nat.ne_of_gt l) (congrArg Fin.val eq_),bit]
    · by_cases eq_ : j=(i x).val
      · subst j;rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)]
        simp [bit]
      · rw [List.getElem_append_right (by simp;omega),List.getElem_replicate]
        simp [show i x≠(⟨j,jw⟩:Fin (w x)) by intro eq;exact eq_ (congrArg Fin.val eq).symm,bit]

end Paper7.NormalBarrier.QuotientRecovery.WordRows
#print axioms Paper7.NormalBarrier.QuotientRecovery.WordRows.reverse_vector
#print axioms Paper7.NormalBarrier.QuotientRecovery.WordRows.address
#print axioms Paper7.NormalBarrier.QuotientRecovery.WordRows.unit_file

