import Paper7.NormalBarrierQuotientWordRows
import Paper7.NormalBarrierQuotientWalshSliceScore

/-! Direct indexed access to the Fourier support of a circuit slice.
The bitmap is computed afresh from the gate file, transported to a
joint address/bitmap tape, and physically indexed. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.SpectralBit
open QuadraticVerifier BinaryModulus.Physical BinaryModulus.Physical.Voting SliceScore
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def file_ (a : Archive) (b : ℕ) := (cube (degree a)).map (PeriodTest.support (Coordinates.form_ a.p b))
theorem flags : ∃D : Decider, ∃o : Fin D.k, ∃A e : ℕ, ∀ (a : Archive) (b : ℕ),
    let P := 2^degree a*(A*((src a b).length+1)^e)
    ∃t≤P, FileCall.Returns D o (Fields.word (src a b)) (Fields.word (file_ a b)) t P := by
  obtain ⟨U,u,A,a,table_⟩ := Slice.Table.framed
  have poly : PolyBound (fun n => A*(n+1)^a+1+(400*(n+2)^2+300)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.pow | apply PolyBound.mul
  obtain ⟨K,e,bill⟩ := poly
  refine ⟨call U u ScoreMachine.first,Preparation.slot u ScoreMachine.firstPort,K,e,?_⟩;intro ar b
  let n := (src ar b).length
  let d := degree ar
  let q := 2^d
  let P := q*(K*(n+1)^e)
  obtain ⟨t,ct,first⟩ := table_ (slice_ ar.p b)
  obtain ⟨v,cv,second⟩ := Loader.delivered false (Coordinates.form_ ar.p b)
  rw [join ar b,CheckWords.support_file] at second
  obtain ⟨z,cz,run_⟩ := FileCall.executed U u ScoreMachine.first ScoreMachine.firstPort _ _ _ t v _ _ first second
  have dk : d≤n := Slice.degree_le (slice_ ar.p b)
  have qp : 0<q := Nat.two_pow_pos _
  have cost : Loader.flagBudget d≤q*(400*(n+2)^2+300) := ((show Loader.flagBudget d≤ScoreMachine.price d by unfold ScoreMachine.price ScoreMachine.markCost;omega).trans (ScoreMachine.budget d)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (Nat.add_le_add_right dk 2) 2)) 300))
  change t≤q*(A*(n+1)^a) at ct
  change v≤Loader.flagBudget d at cv
  have cap : q*(A*(n+1)^a)+1+Loader.flagBudget d≤P := calc
    _ ≤ q*(A*(n+1)^a)+q*1+q*(400*(n+2)^2+300) := by omega
    _ ≤ P := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left q (bill n)
  exact ⟨z,by change z≤P;omega,Files.space_mono run_ (by change max (q*(A*(n+1)^a)) (Loader.flagBudget d)≤P;omega)⟩


structure Task where
  ar : Archive
  b : ℕ
  j : Fin (2^degree ar)
def k_ (p : Task) := degree p.ar
def q (p : Task) := 2^k_ p
def tag_ (p : Task) := Files.pair (src p.ar p.b) (mask (k_ p) p.j.val)
def bit_ (p : Task) := PeriodTest.support (Coordinates.form_ p.ar.p p.b) (Coordinates.big (k_ p) p.j.val)

theorem query : ScaledRounds.Runs tag_ (fun p=>[bit_ p]) q q := by
  let address := fun p : Task=>mask (k_ p) p.j.val
  let key := fun p : Task=>CircuitEncoding.Code.field (k_ p) p.j.val
  let base := fun p : Task=>src p.ar p.b
  let flags_ := fun p : Task=>file_ p.ar p.b
  have left : Prints tag_ key := WordRows.address (snd_ base address) (fun p=>p.j.isLt)
  have head_ : Prints tag_ base := fst_ base address
  obtain ⟨R,r,A,a,raw⟩ := flags
  have sub : ScaledRounds.Runs base flags_ q q := ⟨R,r,A,a,fun p=>raw p.ar p.b⟩
  obtain ⟨H,h,small⟩ := head_.size_bound
  obtain ⟨V,v,B,b,bitmap⟩ := ScaledRounds.after_short (TraceClock.ordinary head_) sub (fun p=>Nat.two_pow_pos _)
    (fun p=>Nat.two_pow_pos _) (fun p=>Nat.two_pow_pos _) H h small
  obtain ⟨U,u,G,g,digits⟩ := left.computes
  let M := ParallelFiles.device U u V v
  let o := ParallelFiles.port U u V v
  have poly : PolyBound (fun n=>3*n+8+G*(n+1)^g+B*(n+1)^b+5*n+2+6+1+(20*(n+1)+20)) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,bill⟩ := poly
  refine ⟨call M o IndexedBit.device,Preparation.slot o IndexedBit.port,K,e,?_⟩;intro p
  let n:=(tag_ p).length
  let d:=k_ p
  let Q:=q p
  let L:=G*(n+1)^g
  let R':=B*(n+1)^b
  have dsmall : d≤n := by
    change k_ p≤(Files.pair (base p) (address p)).length
    rw [NativeDfsLeaf.Product.pair_size,show (address p).length=k_ p from NativeDfsLeaf.MaskFile.size ..];omega
  have qq : 0<Q := Nat.two_pow_pos _
  have lx : (key p).length=d := CircuitEncoding.Code.field_length ..
  have len : (flags_ p).length=Q := (List.length_map ..).trans (cube_size ..)
  obtain ⟨t,ct,l⟩ := digits p
  obtain ⟨v',cv,r'⟩ := bitmap p
  obtain ⟨s,cs,both⟩ := ParallelFiles.both U u V v _ _ _ t v' _ _ l r'
  simp only [Fields.bits_word] at both
  have inside : p.j.val<(flags_ p).length := len ▸ p.j.isLt
  obtain ⟨z,cz,selected⟩ := IndexedBit.file d p.j.val (flags_ p) p.j.isLt inside
  have item : (flags_ p)[p.j.val]=bit_ p := by
    simp only [flags_,file_,Coordinates.cube_order,List.getElem_map,List.getElem_range,bit_,k_]
  rw [item] at selected
  obtain ⟨end_,ce,run_⟩ := FileCall.executed M o IndexedBit.device IndexedBit.port _ _ _ s z _ _ both selected
  let Hx := 3*n+8+t+v'+(5*d+2*Q+6)
  have before : 3*(Fields.word (tag_ p)).1+8+t+v'+PairMedia.fee (Fields.word (key p)).1 (Fields.word (flags_ p)).1=Hx := by
    change 3*n+8+t+v'+(5*(key p).length+2*(flags_ p).length+6)=Hx;rw [lx,len]
  rw [before] at cs run_
  have prices := (IndexedBit.budget d p.j.val p.j.isLt).trans (Nat.mul_le_mul_left Q
    (Nat.add_le_add_right (Nat.mul_le_mul_left 20 (Nat.succ_le_succ dsmall)) 20))
  change t≤L at ct;change v'≤Q*R' at cv
  have cover : Hx+1+IndexedBit.price d p.j.val≤Q*(K*(n+1)^e) := calc
    _ ≤ (3*n+8+L+5*n+6+1)+Q*R'+Q*2+Q*(20*(n+1)+20) := by
      change IndexedBit.price d p.j.val≤Q*(20*(n+1)+20) at prices
      dsimp only [Hx];omega
    _ ≤ Q*(3*n+8+L+5*n+6+1)+Q*R'+Q*2+Q*(20*(n+1)+20) :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ qq) _) _) _
    _ = Q*(3*n+8+G*(n+1)^g+B*(n+1)^b+5*n+2+6+1+(20*(n+1)+20)) := by dsimp only [L,R'];ring
    _ ≤ _ := Nat.mul_le_mul_left Q (bill n)
  exact ⟨end_,by change end_≤Q*(K*(n+1)^e);omega,space_mono run_ (by change max Hx (IndexedBit.price d p.j.val)≤Q*(K*(n+1)^e);omega)⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.SpectralBit
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.SpectralBit.query
