import Paper7.NormalBarrierSparseWalshCITapeCoefficientFile
import Paper7.NormalBarrierSparseWalshCITapeSampleBank
import Paper7.NormalBarrierQuotientWalshOriginal

/-! One compact original-circuit/matrix descriptor is transformed to the
complete binary file of signed Walsh coefficients by one ordinary
run. The binary counter, gate evaluator, true samples, loader, and
all butterfly stages appear in its finite transition table. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapePoint
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh WalshTape CircuitEncoding TapeAffine
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def function (p : Channel) (x : X p.b) := predicate p.c (affine x p.mat p.bias_)
def spectrum_ (p : Channel) := TapeCoefficient.file (function p)
theorem truth_order (p : Channel) : truth p=(cube p.b).map (function p) := by
  rw [Coordinates.cube_order,List.map_map];rfl

theorem framed : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀p:Channel,
    let charge:=rounds p*(K*((descriptor p).length+1)^e)
    ∃t≤charge,FileCall.Returns D o (Fields.word (descriptor p)) (Loader.source (function p)) t charge := by
  obtain ⟨U,u,H,h,header⟩:=widthFile.computes
  obtain ⟨V,v,B_,b,body⟩:=emits
  let fee:=fun n:ℕ=>3*n+8+H*(n+1)^h+B_*(n+1)^b+5*n+2+6
  have poly:PolyBound fee:=by
    dsimp only [fee]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,e,pay⟩:=poly
  refine ⟨ParallelFiles.device U u V v,ParallelFiles.port U u V v,K,e,?_⟩;intro p
  let n:=(descriptor p).length
  let N:=rounds p
  let P:=N*(K*(n+1)^e)
  have pos:0<N:=Nat.two_pow_pos _
  obtain ⟨t,ct,first_⟩:=header p
  obtain ⟨s,cs,table_⟩:=body p
  obtain ⟨z,cz,both⟩:=ParallelFiles.both U u V v _ _ _ t s _ _ first_ table_
  have purchase : 3*n+8+t+s+(5*p.b+2*N+6)≤P := by
    have deg:p.b≤n:=degree_le p
    have lh:=Nat.le_mul_of_pos_left (3*n+8+H*(n+1)^h+5*n+6) pos
    change t≤H*(n+1)^h at ct
    change s≤N*(B_*(n+1)^b) at cs
    calc 3*n+8+t+s+(5*p.b+2*N+6) ≤ N*(3*n+8+H*(n+1)^h+5*n+6)+N*(B_*(n+1)^b)+N*2 := by omega
         _ = N*fee n := by unfold fee;ring
         _ ≤ P := Nat.mul_le_mul_left N (pay n)
  have len : (truth p).length=N := by simp [truth,N]
  have fee_ : 3*(Fields.word (descriptor p)).1+8+t+s+PairMedia.fee (Fields.word (tally p.b)).1 (Fields.word (truth p)).1≤P := by
    change 3*n+8+t+s+PairMedia.fee (tally p.b).length (truth p).length≤P
    simpa only [PairMedia.fee,tally,List.length_replicate,len] using purchase
  simp only [Fields.bits_word] at both
  have src : Loader.source (function p)=Fields.word (Files.pair (tally p.b) (truth p)) := by
    rw [Loader.source,Loader.packet_eq,truth_order]
  rw [src]
  exact ⟨z,cz.trans fee_,space_mono both fee_⟩

theorem transformed : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀p:Channel,
    let charge:=rounds p*(K*((descriptor p).length+1)^e)
    ∃t≤charge,FileCall.Returns D o (Fields.word (descriptor p)) (Fields.word (spectrum_ p)) t charge := by
  obtain ⟨U,u,A,a,before⟩:=framed
  let fee:=fun L:ℕ=>A*(L+1)^a+1+(40*(L+1)^2+60)
  have poly:PolyBound fee:=by
    dsimp only [fee]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,e,price⟩:=poly
  refine ⟨call U u TapeCoefficient.machine,Preparation.slot u TapeCoefficient.outputTape,K,e,?_⟩
  intro p
  let N:=rounds p
  let L:=(descriptor p).length
  let a_:=N*(A*(L+1)^a)
  let b_:=Loader.budget p.b
  let P:=N*(K*(L+1)^e)
  obtain ⟨t,ct,in_⟩:=before p
  obtain ⟨s,cs,fft⟩:=TapeCoefficient.physical (function p)
  obtain ⟨z,cz,full⟩:=FileCall.executed U u TapeCoefficient.machine TapeCoefficient.outputTape _ _ _ t s a_ b_ in_ fft
  have pos:0<N:=Nat.two_pow_pos _
  have deg:p.b≤L:=degree_le p
  have cap:b_≤N*(40*(L+1)^2+60) := (Loader.transform_price p.b).trans (Nat.mul_le_mul_left N
    (Nat.add_le_add_right (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (Nat.succ_le_succ deg) 2)) 60))
  have bound:a_+1+b_≤P:=calc
    _ ≤ N*(A*(L+1)^a)+N*1+N*(40*(L+1)^2+60) := by dsimp only [a_];omega
    _ = N*fee L := by unfold fee;ring
    _ ≤ P := Nat.mul_le_mul_left N (price L)
  change t≤a_ at ct;change s≤b_ at cs
  exact ⟨z,by change z≤P;omega,space_mono full (by change max a_ b_≤P;omega)⟩

end Paper7.NormalBarrier.SparseWalshCI.TapePoint
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapePoint.transformed

