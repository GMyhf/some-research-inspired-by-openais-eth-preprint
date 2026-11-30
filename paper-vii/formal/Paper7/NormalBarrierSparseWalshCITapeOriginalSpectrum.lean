import Paper7.NormalBarrierSparseWalshCITapeSeedChannels
import Paper7.NormalBarrierSparseWalshCITapeSpectrumBank
import Paper7.NormalBarrierSparseWalshCITapeSpectrumRead

/-! A single finite ordinary multitape machine receives a single circuit
and its binary sparsity cap. Its execution constructs the finite field,
the noncube, every seed and every compact channel, runs the real gates
at each affine point, and physically writes the packed short spectra. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery TraceSlices Condenser
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem media_length {α:Type} (f:α→Word) (xs:List α) (l:ℕ) (h:∀a∈xs,(f a).length=l) :
    (Scratch.Map.media f xs).length=xs.length*(2*l+1) := by
  induction xs with
  | nil=>simp [Scratch.Map.media,Scratch.Map.records]
  | cons a xs ih=>
    have step:=ih (fun b hb=>h b (by simp [hb]))
    change ((Scratch.Map.record (f a))++Scratch.Map.media f xs).length=(xs.length+1)*(2*l+1)
    simp only [List.length_append,Scratch.Map.record,Scratch.Map.pairs_size,List.length_singleton,step,h a (by simp)]
    ring

def Origin.descriptors (p:Origin) (t:ℕ):=Scratch.Map.media TapePoint.descriptor (TapePoint.family p.c (p.lib t))
def Origin.spectra (p:Origin) (t:ℕ):=Scratch.Map.records (TapePoint.spectra p.c (p.lib t))

theorem descriptor_length (p:Origin) (t:ℕ) : (p.descriptors t).length=
    (2^(p.degree t)*(p.v+1))*(2*TapePoint.recordSize p.c (p.B t)+1) := by
  rw [Origin.descriptors,media_length _ _ (TapePoint.recordSize p.c (p.B t))]
  · simp only [TapePoint.family,List.length_map,TapeMeasure.channel_length];rfl
  · intro a member;obtain ⟨_,_,rfl⟩:=List.mem_map.mp member
    exact TapePoint.source_size _

theorem spectra_from_source (t:ℕ) (tp:0<t) : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀p:Origin,
    let bound:=2^(p.B t)*(K*(p.source.length+1)^e)
    ∃j≤bound,FileCall.Returns D o (Fields.word p.source) (Fields.word (p.spectra t)) j bound := by
  have prep:=collect_source t tp
  obtain ⟨H,h,volume⟩:=prep.size_bound
  obtain ⟨P,po,A,a,stage⟩:=prep
  obtain ⟨V,vo,G,g,bank⟩:=TapePoint.spectral_bank
  let size:=fun n=>H*(n+1)^h
  let bill:=fun n=>A*(n+1)^a+1+size n*(G*(size n+1)^g)+2
  have fee:PolyBound bill:=by
    dsimp only [bill,size]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,price⟩:=fee
  refine ⟨call P po V,Preparation.slot po vo,K,e,?_⟩;intro p
  let n:=p.source.length
  let l:=TapePoint.recordSize p.c (p.B t)
  let ch:=2^(p.degree t)*(p.v+1)
  let N:=2^(p.B t)
  let data:=p.descriptors t
  let F:=A*(n+1)^a
  let R:=ch*N*(G*(l+1)^g)+2
  have shape:data.length=ch*(2*l+1):=descriptor_length p t
  have chp:0<ch:=Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  have np:0<N:=Nat.two_pow_pos _
  have whole:data.length≤size n:=volume p
  have channels:ch≤size n:=(Nat.le_mul_of_pos_right ch (Nat.succ_pos (2*l))).trans (shape.ge.trans whole)
  have record:l≤size n:=by
    have lim:2*l+1≤data.length:=(Nat.le_mul_of_pos_left _ chp).trans shape.ge
    omega
  have unitFee:G*(l+1)^g≤G*(size n+1)^g:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (by omega) g)
  have costStage:ch*(G*(l+1)^g)≤size n*(G*(size n+1)^g):=Nat.mul_le_mul channels unitFee
  obtain ⟨i,ci,first⟩:=stage p
  obtain ⟨j,cj,second⟩:=bank p.n (p.m t) (p.degree t) (2^(p.degree t)) p.c (p.lib t)
  obtain ⟨k,ck,state⟩:=FileCall.executed P po V vo _ _ _ i j F R first second
  have add:(F+1+2)≤N*(F+1+2):=Nat.le_mul_of_pos_left _ np
  have mult:=Nat.mul_le_mul_left N costStage
  have total:k≤N*(K*(n+1)^e):=by
    change i≤F at ci
    change j≤ch*N*(G*(l+1)^g)+2 at cj
    apply le_trans _ (Nat.mul_le_mul_left N (price n))
    change k≤N*(F+1+size n*(G*(size n+1)^g)+2)
    nlinarith only [ck,ci,cj,add,mult]
  exact ⟨k,total,space_mono (FileCall.from_clock _ _ _ _ k ⟨state.1,state.2.1,state.2.2.1⟩) total⟩

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.spectra_from_source

