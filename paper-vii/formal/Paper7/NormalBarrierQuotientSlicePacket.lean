import Paper7.NormalBarrierQuotientParallelFiles
import Paper7.NormalBarrierTracePhysicalBare

/-! The dimension and the full slice table are paired in one standard
binary file. The computation starts with the original topological gate
file and only its small choice of field and slice coordinates. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table
open NativeDfsControl NativeDfsControl.Files QuadraticVerifier CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def packet (p : Context) := Files.pair (tally (width p)) (truth p)
def knobs (p : Context) := Files.pair (tally p.w) (Files.pair (RawTape.bits p.m) (RawTape.bits p.b))
def bare (p : Context) := Files.pair (Code.write p.C) (knobs p)

theorem framed : ∃ D : Decider, ∃ o : Fin D.k, ∃ A e : ℕ, ∀ p : Context,
    let P := rounds p * (A*((tag_ p).length+1)^e)
    ∃ t ≤ P, FileCall.Returns D o (Fields.word (tag_ p)) (Fields.word (packet p)) t P := by
  obtain ⟨U,u,H,h,head⟩ := dimensions.computes
  obtain ⟨V,v,B,b,table_⟩ := emits
  let billing := fun n : ℕ => 3*n+8+H*(n+1)^h+B*(n+1)^b+5*n+2+6
  have poly : PolyBound billing := by
    dsimp only [billing]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,pay⟩ := poly
  refine ⟨QuotientRecovery.ParallelFiles.device U u V v,QuotientRecovery.ParallelFiles.port U u V v,A,e,?_⟩
  intro p
  let n := (tag_ p).length
  let N := rounds p
  let P := N*(A*(n+1)^e)
  have pos : 0<N := Nat.two_pow_pos _
  obtain ⟨t,ct,first⟩ := head p
  obtain ⟨v',cv,second⟩ := table_ p
  obtain ⟨z,cz,both⟩ := QuotientRecovery.ParallelFiles.both U u V v _ _ _ t v' _ _ first second
  have bought : 3*n+8+t+v'+(5*width p+2*N+6) ≤ P := by
    have a := degree_le p
    change width p≤n at a
    have l := Nat.le_mul_of_pos_left (3*n+8+H*(n+1)^h+5*n+6) pos
    change t≤H*(n+1)^h at ct
    change v'≤N*(B*(n+1)^b) at cv
    calc 3*n+8+t+v'+(5*width p+2*N+6) ≤ N*(3*n+8+H*(n+1)^h+5*n+6)+N*(B*(n+1)^b)+N*2 := by omega
         _ = N*(billing n) := by unfold billing; ring
         _ ≤ P := Nat.mul_le_mul_left N (pay n)
  have len : (truth p).length = N := by simp [truth,N]
  simp only [Fields.bits_word] at both
  have charge : 3*(Fields.word (tag_ p)).1+8+t+v'+PairMedia.fee (Fields.word (tally (width p))).1 (Fields.word (truth p)).1 ≤ P := by
    change 3*n+8+t+v'+PairMedia.fee (tally (width p)).length (truth p).length ≤ P
    simpa only [PairMedia.fee,tally,List.length_replicate,len] using bought
  exact ⟨z,cz.trans charge,space_mono both charge⟩

theorem original : ∃ D : Decider, ∃ o : Fin D.k, ∃ A e : ℕ, ∀ p : Context,
    let n := p.w+(Code.write p.C).length+(knobs p).length
    let P := rounds p*(A*(n+1)^e)
    ∃ t ≤ P, FileCall.Returns D o (Fields.word (bare p)) (Fields.word (packet p)) t P := by
  obtain ⟨U,u,A,a,prepare⟩ := Bare.prepare Context.w Context.C knobs
  obtain ⟨V,v,B,b,target⟩ := framed
  have poly : PolyBound (fun n => A*(n+1)^a+1+B*(4*(n+1)+1)^b) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,pay⟩ := poly
  refine ⟨call U u V,Preparation.slot u v,C,c,?_⟩; intro p
  let n := p.w+(Code.write p.C).length+(knobs p).length
  let N := rounds p
  let cap := C*(n+1)^c
  let P := A*(n+1)^a
  let Q := B*((tag_ p).length+1)^b
  obtain ⟨t,ct,l⟩ := prepare p
  obtain ⟨u',cu,r⟩ := target p
  obtain ⟨z,cz,done_⟩ := FileCall.executed U u V v _ _ _ t u' P (N*Q) l r
  have len : (tag_ p).length≤4*(n+1) := by
    change (Files.pair (ExplicitFile.word p.C) (knobs p)).length≤4*(n+1)
    simp only [ExplicitFile.word,NativeDfsLeaf.Product.pair_size,List.length_append,ResidueSegments.unary_length]
    dsimp only [n]; omega
  have fits : P+1+Q≤cap := (Nat.add_le_add_left (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.succ_le_succ len) b)) _).trans (pay n)
  have pos : 0<N := Nat.two_pow_pos _
  have sum_ : P+1+N*Q ≤ N*cap := calc
    P+1+N*Q ≤ N*(P+1)+N*Q := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _
    _ ≤ N*cap := by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ fits
  change t≤P at ct
  change u'≤N*Q at cu
  exact ⟨z,by change z≤N*cap; omega,space_mono done_ (by change max P (N*Q) ≤ N*cap; omega)⟩

end Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table

#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table.original
