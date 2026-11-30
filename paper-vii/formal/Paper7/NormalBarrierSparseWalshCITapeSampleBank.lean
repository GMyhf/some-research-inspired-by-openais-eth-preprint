import Paper7.NormalBarrierSparseWalshCITapePointStream

/-! A single ordinary machine collects the whole nonadaptive truth
bank from one compact record per seed/mask. It physically constructs
each point, evaluates the original gates exactly once per indexed
request, copies the answer and rewinds the output. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapePoint
open QuadraticVerifier QuotientRecovery TraceSlices CircuitEncoding Condenser Storage TapeQueries
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def channel (c : Circuit (Fin w)) (M : Blocks (prepare w).width m d) (f : Option (Fin (prepare w).width)) : Channel :=
  ⟨w,m*d,c,fun i j=>(prepare w).project (fun r=>bitColumn M r j) i,(prepare w).project (TapeQueries.bias f)⟩
def family (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :=
  (TapeMeasure.channels q (prepare w).width).map fun tf=>channel c (bank[tf.1.val]'tf.1.isLt) tf.2

theorem truth_file (c : Circuit (Fin w)) (M : Blocks (prepare w).width m d) (f : Option (Fin (prepare w).width)) :
    truth (channel c M f)=(WalshTape.cube (m*d)).map (fun a=>extended (predicate c) (matrixAddress M f a)) := by
  rw [WalshTape.Coordinates.cube_order,List.map_map]
  apply List.map_congr_left;intro i _
  exact TapeQueries.point c M f (WalshTape.Coordinates.big (m*d) i)

def recordSize (c : Circuit (Fin w)) (b : ℕ) :=
  2*(ExplicitFile.word c).length+(2*b+(2*(w*b)+w+1)+1)+1

theorem source_size (p : Channel) : (descriptor p).length=recordSize p.c p.b := by
  simp [descriptor,recordSize,NativeDfsLeaf.Product.pair_size,tally,TapeAffine.grid,ShiftVector.size]

def outputs (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :=
  (TapeMeasure.channels q (prepare w).width).map fun tf=>(WalshTape.cube (m*d)).map
    (fun a=>extended (predicate c) (matrixAddress (bank[tf.1.val]'tf.1.isLt) tf.2 a))

theorem sampling : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀(w m d q:ℕ) (c:Circuit (Fin w))
    (bank:Vector (Blocks (prepare w).width m d) q),
    let cost:=q*((prepare w).width+1)*2^(m*d)*(K*(recordSize c (m*d)+1)^e)+2
    ∃t≤cost,FileCall.Returns D o (Fields.word (Scratch.Map.media descriptor (family c bank)))
      (Fields.word (Scratch.Map.records (outputs c bank))) t cost := by
  obtain ⟨U,u,A,a,one⟩:=emits
  let poly:=fun L=>7*L+6*(A*(L+1)^a)+19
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
  have len (p:Channel) : (truth p).length=rounds p:=by simp [truth]
  have valid (p:Channel) (_:p∈ch) : Scratch.Map.Valid U u descriptor truth T p := by
    obtain ⟨t,ct,run_⟩:=one p;exact ⟨t,ct,run_.1,run_.2.1,run_.2.2.1⟩
  obtain ⟨t,ct,state⟩:=Scratch.Map.executes U u ch descriptor truth T valid
  have j:=TapeBatch.measure descriptor truth T ch L n (n*small) (fun p hp=>(rows p hp).1.le)
    (fun p hp=>((len p).trans (rows p hp).2).le) (fun p hp=>by dsimp only [T];rw [(rows p hp).1,(rows p hp).2])
  have cp:0<n:=Nat.two_pow_pos _
  have fee : 7*L+6*(n*small)+4*n+15≤n*(K*(L+1)^e) := by
    apply le_trans _ (Nat.mul_le_mul_left n (buy L))
    have k:=Nat.le_mul_of_pos_left (7*L+15) cp
    change 7*L+6*(n*small)+4*n+15≤n*(7*L+6*small+19)
    nlinarith only [k]
  have num:ch.length=q*((prepare w).width+1) := by simp only [ch,family,List.length_map,TapeMeasure.channel_length]
  have bill: t≤q*((prepare w).width+1)*n*(K*(L+1)^e)+2 := by
    have lim:=ct.trans (j.trans (Nat.add_le_add_right (Nat.mul_le_mul_left ch.length fee) 2))
    simpa only [num,Nat.mul_assoc] using lim
  have out_ : Scratch.Map.media truth ch=Scratch.Map.records (outputs c bank) := by
    simp [Scratch.Map.media,ch,family,outputs,List.map_map,Function.comp_def,truth_file]
  rw [out_] at state
  exact ⟨t,bill,space_mono (FileCall.from_clock _ _ _ _ t state) bill⟩

end Paper7.NormalBarrier.SparseWalshCI.TapePoint
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapePoint.sampling

