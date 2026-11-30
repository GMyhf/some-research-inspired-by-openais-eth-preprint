import Paper7.NormalBarrierQuotientTruthSample
import Paper7.NormalBarrierQuotientSliceTable

/-! An actual binary counter emits all addresses of the minimal quotient,
including the unique rank-zero address. Each produced bit is a justified
back substitution and source-circuit evaluation in the same run. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthTable
open QuadraticVerifier BinaryModulus.Physical Gaussian
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Collection.Stream

def rounds (p : Case) := 2^Recovered.d p
def tag_ (p : Case) := Files.pair (Working.file_ p) (tally (Recovered.d p))
def state (p : Case) (j : ℕ) := Files.pair (Working.file_ p) (mask (Recovered.d p) j)
def previous (p : Case) : ℕ→Bool | 0=>false | j+1=>TruthSample.result_ p j
def box (p : Case) := payload (rounds p) (previous p) (state p)
abbrev Job := Σp : Case,Fin (rounds p)
def input (x : Job) := true::box x.1 x.2.val
def output_ (x : Job) := true::box x.1 (x.2.val+1)
def truth (p : Case) := (List.range (rounds p)).map (TruthSample.result_ p)

theorem ordered (p : Case) : truth p=(Recovered.data p).truth.toList := by
  apply List.ext_getElem
  · simp [truth,rounds,Recovered.data]
  · intro j h _
    have lim:j<2^Recovered.d p := by simpa [truth,rounds] using h
    simp only [truth,List.getElem_map,List.getElem_range,Recovered.data,Vector.getElem_toList,Vector.getElem_ofFn,Recovered.numbered_big]
    rfl

set_option maxHeartbeats 800000 in
theorem worker : Computes input output_ := by
  let pbit:=fun x : Job=>previous x.1 x.2.val
  let flag:=fun x : Job=>decide (x.2.val=rounds x.1)
  let st:=fun x : Job=>state x.1 x.2.val
  let w:=fun x : Job=>Working.file_ x.1
  let key:=fun x : Job=>mask (Recovered.d x.1) x.2.val
  let over:=fun x : Job=>decide (x.2.val+1=rounds x.1)
  let later:=fun x : Job=>mask (Recovered.d x.1) (x.2.val+1)
  have payload_ : Prints input st :=
    ((dropOne (fun _:Job=>true) (fun x=>box x.1 x.2.val)).then_ (dropOne pbit (fun x=>flag x::st x))).then_ (dropOne flag st)
  have head:=payload_.then_ (fst_ w key)
  have pos:=payload_.then_ (snd_ w key)
  let task:=fun p : Job=>(p.1,p.2.val)
  have request_ : Prints input (TruthSample.tag_∘task) := payload_.congr (by intro p;rfl)
  have answer := request_.computes.then_ (TruthSample.file.reindex task)
  have advance : Prints input (fun p=>over p::later p) := pos.then_ (advanced.reindex
    (fun x : Job=>(⟨Recovered.d x.1,x.2.val,x.2.isLt⟩:Cursor)))
  have done_:=advance.then_ (takeBit over later)
  have next:=head.both (advance.then_ (dropOne over later))
  have row_:=done_.append next
  have join_:=answer.append row_.computes
  have all_:=(constant input [true]).computes.append join_
  exact all_.congr (by intro p;rfl)

theorem initial : Prints tag_ (fun p=>Exchange.Controller.source true (box p 0)) := by
  let head:=Working.file_
  let dim:=fun p=>tally (Recovered.d p)
  have rec_ : Prints tag_ (fun p=>state p 0) := (fst_ head dim).both (Slice.zeros (snd_ head dim))
  have raw : Prints tag_ (fun p=>true::box p 0) := ((constant tag_ [true,false,false]).append rec_).congr
    (fun p=>by simp [box,payload,previous,rounds,Nat.ne_of_lt (Nat.two_pow_pos _)])
  exact (raw.then_ (substitute _ (fun b=>[true,b]))).append (constant tag_ [false])

theorem emits : ∃ D : Decider, ∃ o : Fin D.k, ∃ A e : ℕ, ∀ p : Case,
    let P := rounds p * (A*((tag_ p).length+1)^e)
    ∃ t ≤ P, FileCall.Returns D o (Fields.word (tag_ p)) (Fields.word (truth p)) t P := by
  obtain ⟨J,j,B,b,local_⟩ := worker
  let host := QuotientRecovery.Collection.Stream.decider J j
  let port := QuotientRecovery.Collection.Stream.export_ J j
  obtain ⟨D,o,C,c,first⟩ := Files.forward initial host port
  let L := fun n : ℕ => 8*(n+1)+2
  let base := fun n : ℕ => B*(L n+2)^b
  let bill := fun n : ℕ => C*(n+1)^c+1+(116*(L n+1)+28*base n+10)+3
  have bounded : PolyBound bill := by
    dsimp only [bill,L,base]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,poly⟩ := bounded
  refine ⟨D,o,A,e,?_⟩; intro p
  let n := (tag_ p).length
  let N := rounds p
  let P := N*(A*(n+1)^e)
  have pos : 0<N := Nat.two_pow_pos _
  have room (h : ℕ) (_ : h≤N) : (box p h).length ≤ L n := by
    simp only [box,payload,List.length_cons,state,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size]
    dsimp only [n,L,tag_];rw [NativeDfsLeaf.Product.pair_size];simp only [tally,List.length_replicate];omega
  have one_ (h : ℕ) (small : h<N) : ∃ t ≤ base n, FileCall.Returns J j (Fields.word (true::box p h))
      (Fields.word (true::box p (h+1))) t (base n) := by
    let job : Job := ⟨p,⟨h,small⟩⟩
    obtain ⟨t,ct,ok⟩ := local_ job
    have total : B*((input job).length+1)^b ≤ base n := by
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
      change (true::box p h).length+1 ≤ L n+2
      rw [List.length_cons]; have := room h small.le; omega
    exact ⟨t,ct.trans total,space_mono ok total⟩
  let S := N*(116*(L n+1)+28*base n+10)+N+2
  obtain ⟨t,ct,collected⟩ := run_all J j N (L n) (base n) (base n) (previous p) (state p) pos room one_
  have eq_ : Collection.Stream.bytes N (previous p) = truth p := rfl
  rw [eq_] at collected
  obtain ⟨u,cu,end_⟩ := first p (Fields.word (truth p)) t S collected
  have charged : C*(n+1)^c+1+S ≤ P := by
    calc C*(n+1)^c+1+S ≤ N*(C*(n+1)^c+1)+N*(116*(L n+1)+28*base n+10)+N*3 := by
           have z := Nat.le_mul_of_pos_left (C*(n+1)^c+1) pos
           dsimp only [S]; omega
         _ = N*bill n := by unfold bill; ring
         _ ≤ P := Nat.mul_le_mul_left N (poly n)
  change t≤S at ct
  change u≤C*(n+1)^c+1+t at cu
  exact ⟨u,by change u≤P; omega,space_mono end_ (by change max (C*(n+1)^c) S≤P; omega)⟩


theorem from_work : ScaledRounds.Runs Working.file_ (fun p=>(Recovered.data p).truth.toList) rounds rounds := by
  have prep : Computes Working.file_ tag_ := (copy Working.file_).computes.both Working.rank_
  obtain ⟨D,o,A,e,run_⟩:=emits
  have target : ScaledRounds.Runs tag_ (fun p=>(Recovered.data p).truth.toList) rounds rounds := by
    refine ⟨D,o,A,e,?_⟩;intro p;have h:=run_ p;rw [ordered p] at h;exact h
  exact ScaledRounds.before_poly prep target (fun _=>Nat.two_pow_pos _) (fun _=>Nat.two_pow_pos _)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthTable
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthTable.from_work
