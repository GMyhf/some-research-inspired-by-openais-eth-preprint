import Paper7.NormalBarrierQuotientWalshSingleInput
import Paper7.NormalBarrierQuotientWalshCoordinates
import Paper7.NormalBarrierQuotientSlicePacket

/-! One fixed ordinary machine from the bare gate file and the small field
and slice parameters to all exact modular Walsh words. No table or
arithmetic bank is supplied at the initial configuration. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding ReductionLanguages QuadraticVerifier
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting

theorem transform_price (k : ℕ) : budget k ≤ 2^k*(40*(k+1)^2+60) := by
  let q := 2^k
  have pos : 0<q := Nat.two_pow_pos _
  have a := Nat.le_mul_of_pos_left (2*k+5+18*k) pos
  dsimp only [budget,cost]
  change 2*k+2+q*(2*k+3)+(q*(k+1)+2)+1+k*(16*(q*(k+1))+18) ≤ _
  change 2*k+2+q*(2*k+3)+(q*(k+1)+2)+1+k*(16*(q*(k+1))+18) ≤ q*(40*(k+1)^2+60)
  nlinarith only [a,Nat.zero_le (q*k),Nat.zero_le (q*k*k),Nat.zero_le q]

set_option maxHeartbeats 1200000 in
theorem from_circuit : ∃ D : Decider, ∃ bank : Fin 2 → Fin D.k, ∃ A e : ℕ,
    ∀ (p : Problem) [Fact (Irreducible (divisor p.m))] (b : ℕ),
    let ctx := slice_ p b
    let n := p.w+(Code.write p.C).length+(Slice.Table.knobs ctx).length
    let P := 2^k p*(A*(n+1)^e)
    let ws := IntegerFile.pack (k p+1) ((cube (k p)).map (FastWalsh.coefficient (indicator (Coordinates.form_ p b))))
    let init := D.initial (Fields.word (Slice.Table.bare ctx))
    ∃ t ≤ P, let S := run D.machine init t
      D.stopped S ∧ (∀ l, S.head (bank l)=0) ∧
      (∀ l z h, S.tape (bank l) z h = symbol.put (sym none ws z) (TrackPairs.index l h)) ∧
      Contained D.machine init t P := by
  obtain ⟨U,u,A,a,table_⟩ := Slice.Table.original
  let V := binary fft
  let bank_ := fun l : Fin 2 => Preparation.slot u (TrackPairs.index (1:Fin 5) l)
  have poly : PolyBound (fun n => A*(n+1)^a+1+(40*(n+1)^2+60)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,bill⟩ := poly
  refine ⟨call U u V,bank_,C,c,?_⟩;intro p _ b
  let ctx := slice_ p b
  let k_ := k p
  let f := Coordinates.form_ p b
  let n := p.w+(Code.write p.C).length+(Slice.Table.knobs ctx).length
  let P := 2^k_*(C*(n+1)^c)
  let I := Fields.word (Slice.Table.bare ctx)
  let J := Fields.word (Slice.Table.packet ctx)
  obtain ⟨t,ct,one⟩ := table_ ctx
  obtain ⟨v,cv,s,ran,halt,bank,_⟩ := raw_transform f
  have io : source f=J := by
    rw [source,packet_eq,←Coordinates.source p b];rfl
  rw [io] at ran halt
  obtain ⟨z,cz,ended,outputs,_⟩ := postcall U V u I J t v one.1 one.2.1 one.2.2.1 halt
  have size_ : k_≤n := by
    dsimp only [n,Slice.Table.knobs,ctx,slice_,k_]
    simp only [NativeDfsLeaf.Product.pair_size,RawTape.bits_length];unfold Voting.k;omega
  have hi : budget k_≤2^k_*(40*(n+1)^2+60) := (transform_price k_).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ size_) _)) _))
  change t≤2^k_*(A*(n+1)^a) at ct
  have cover : z≤P := calc
    z≤t+1+v := cz
    _ ≤ 2^k_*(A*(n+1)^a)+2^k_*1+2^k_*(40*(n+1)^2+60) := by
      have q := Nat.two_pow_pos k_; change v≤budget k_ at cv;omega
    _ ≤ P := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left _ (bill n)
  let ws := IntegerFile.pack (k_+1) ((cube k_).map (FastWalsh.coefficient (indicator f)))
  have observedHead : s.head 1=0 := congrArg (fun C => C.head 0) bank
  have observedCell (z : ℤ) (h : Fin 4) : s.tape 1 z h=symbol.put (sym none ws z) h :=
    congrArg (fun C => C.tape 0 z h) bank
  refine ⟨z,cover,ended,?_,?_,?_⟩
  · intro l
    have eq_ := (outputs (TrackPairs.index (1:Fin 5) l)).1
    rw [show run V.machine (V.initial J) v=TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) s) from ran] at eq_
    change _ = _ at eq_
    exact eq_.trans (by simp only [TrackPairs.media,TrackPairs.coordinates_index,Sequential.rightState,observedHead])
  · intro l x h
    have eq_ := (outputs (TrackPairs.index (1:Fin 5) l)).2
    rw [show run V.machine (V.initial J) v=TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) s) from ran] at eq_
    exact (congrArg (fun T => T x h) eq_).trans (by
      simp only [TrackPairs.media,TrackPairs.coordinates_index,Sequential.rightState];exact observedCell x _)
  · let D := call U u V
    intro j hj i
    have bounds := reach D.machine (D.initial I) j i
    change 0-(j:ℤ)≤_ ∧ _≤0+(j:ℤ) at bounds
    change -(P:ℤ)≤(run D.machine (D.initial I) j).head i ∧ (run D.machine (D.initial I) j).head i≤(P:ℤ)
    omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.from_circuit
