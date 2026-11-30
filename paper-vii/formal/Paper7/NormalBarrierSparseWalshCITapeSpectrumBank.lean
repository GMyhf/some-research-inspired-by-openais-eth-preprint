import Paper7.NormalBarrierSparseWalshCITapeChannelTransform

/-! One ordinary binary machine turns the compact seed/mask description
file into all signed short spectra of the original circuit. The input
contains only circuits, affine matrices and offsets. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapePoint
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape CircuitEncoding Condenser Storage TapeQueries
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem payload_size (z:List ℤ) (k:ℕ) : (TapeCoefficient.payload k z).length=z.length*k := by
  induction z with
  | nil=>simp [TapeCoefficient.payload]
  | cons a z ih=>
    change (NativeBinary.encode k (a:FinitePrecision.Word k)++TapeCoefficient.payload k z).length=(_+1)*_
    simp only [List.length_append,NativeBinary.encode_length,ih,Nat.succ_mul,Nat.add_comm k]

theorem spectrum_size (p:Channel) : (spectrum_ p).length=rounds p*(p.b+1) := by
  unfold spectrum_ TapeCoefficient.file
  rw [payload_size,List.length_map,cube_size]
  rfl

theorem real_function (c:Circuit (Fin w)) (M:Blocks (prepare w).width m d) (f:Option (Fin (prepare w).width)) :
    function (channel c M f)=fun a=>extended (predicate c) (matrixAddress M f a) :=
  funext (TapeQueries.point c M f)

def spectra (c:Circuit (Fin w)) (bank:Vector (Blocks (prepare w).width m d) q) :=
  (TapeMeasure.channels q (prepare w).width).map fun tf=>TapeCoefficient.file
    (fun a=>extended (predicate c) (matrixAddress (bank[tf.1.val]'tf.1.isLt) tf.2 a))

theorem spectral_bank : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀(w m d q:ℕ) (c:Circuit (Fin w))
    (bank:Vector (Blocks (prepare w).width m d) q),
    let cost:=q*((prepare w).width+1)*2^(m*d)*(K*(recordSize c (m*d)+1)^e)+2
    ∃t≤cost,FileCall.Returns D o (Fields.word (Scratch.Map.media descriptor (family c bank)))
      (Fields.word (Scratch.Map.records (spectra c bank))) t cost := by
  obtain ⟨U,u,A,a,one⟩:=transformed
  let poly:=fun L=>7*L+6*(A*(L+1)^a)+4*(L+1)+15
  have bound : PolyBound poly:=by
    dsimp only [poly]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,e,buy⟩:=bound
  refine ⟨Scratch.Map.device U u,Scratch.Map.output U u,K,e,?_⟩;intro w m d q c bank
  let ch:=family c bank
  let n:=2^(m*d)
  let L:=recordSize c (m*d)
  let small:=A*(L+1)^a
  let T:=fun p:Channel=>rounds p*(A*((descriptor p).length+1)^a)
  have rows (p:Channel) (h:p∈ch) : (descriptor p).length=L ∧ rounds p=n := by
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp h
    exact ⟨source_size _,rfl⟩
  have valid (p:Channel) (_:p∈ch) : Scratch.Map.Valid U u descriptor spectrum_ T p := by
    obtain ⟨t,ct,run_⟩:=one p;exact ⟨t,ct,run_.1,run_.2.1,run_.2.2.1⟩
  obtain ⟨t,ct,state⟩:=Scratch.Map.executes U u ch descriptor spectrum_ T valid
  have j:=TapeBatch.measure descriptor spectrum_ T ch L (n*(L+1)) (n*small) (fun p hp=>(rows p hp).1.le)
    (fun p hp=>by rw [spectrum_size,(rows p hp).2];apply Nat.mul_le_mul_left;exact Nat.succ_le_succ ((degree_le p).trans (rows p hp).1.le))
    (fun p hp=>by dsimp only [T];rw [(rows p hp).1,(rows p hp).2])
  have cp:0<n:=Nat.two_pow_pos _
  have fee : 7*L+6*(n*small)+4*(n*(L+1))+15≤n*(K*(L+1)^e) := by
    apply le_trans _ (Nat.mul_le_mul_left n (buy L))
    have k:=Nat.le_mul_of_pos_left (7*L+15) cp
    change 7*L+6*(n*small)+4*(n*(L+1))+15≤n*(7*L+6*small+4*(L+1)+15)
    nlinarith only [k]
  have num:ch.length=q*((prepare w).width+1) := by simp only [ch,family,List.length_map,TapeMeasure.channel_length]
  have bill: t≤q*((prepare w).width+1)*n*(K*(L+1)^e)+2 := by
    have lim:=ct.trans (j.trans (Nat.add_le_add_right (Nat.mul_le_mul_left ch.length fee) 2))
    simpa only [num,Nat.mul_assoc] using lim
  have out_ : Scratch.Map.media spectrum_ ch=Scratch.Map.records (spectra c bank) := by
    simp [Scratch.Map.media,ch,family,spectra,List.map_map,Function.comp_def,spectrum_,real_function]
  rw [out_] at state
  exact ⟨t,bill,space_mono (FileCall.from_clock _ _ _ _ t state) bill⟩

end Paper7.NormalBarrier.SparseWalshCI.TapePoint
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapePoint.spectral_bank

