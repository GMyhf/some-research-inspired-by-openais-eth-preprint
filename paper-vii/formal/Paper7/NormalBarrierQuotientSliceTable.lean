import Paper7.NormalBarrierQuotientStreamRun
import Paper7.NormalBarrierTracePhysicalSliceFile
import Paper7.NativeDfsFileForward

/-! Every bit of a trace-slice truth table is obtained from the original
gate evaluator. The standard input consists of the circuit and its small
field description. Only the output tape grows with the slice size. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery.Collection.Stream

def rounds (p : Context) := 2^width p
def previous (p : Context) : ℕ → Bool | 0 => false | j+1 => sample p j
def box (p : Context) := payload (rounds p) (previous p) (state p)
def input (a : Job) : Word := true :: box a.p a.j
def output_ (a : Job) : Word := true :: box a.p (a.j+1)
def truth (p : Context) := (List.range (rounds p)).map (sample p)

theorem worker : Prints input output_ := by
  let pbit := fun a : Job => previous a.p a.j
  let flag := fun a : Job => decide (a.j=rounds a.p)
  let st := fun a : Job => state a.p a.j
  have body : Prints input st :=
    ((dropOne (fun _ : Job => true) (fun a => box a.p a.j)).then_
      (dropOne pbit (fun a => flag a::st a))).then_ (dropOne flag st)
  have src_ : Prints input Slice.src := (constant input [false]).append body
  exact (constant input [true]).append ((src_.then_ verdict).append (src_.then_ one_step))

theorem initial : Prints tag_ (fun p => Exchange.Controller.source true (box p 0)) := by
  have positive (p : Context) : 0<rounds p := Nat.two_pow_pos _
  have raw : Prints tag_ (fun p => true::box p 0) :=
    ((constant tag_ [true,false,false]).append initial_file).congr (fun p => by
      simp [box,payload,previous,Nat.ne_of_lt (positive p)])
  have pairs_ := raw.then_ (substitute _ (fun b => [true,b]))
  exact pairs_.append (constant tag_ [false])

theorem emits : ∃ D : Decider, ∃ o : Fin D.k, ∃ A e : ℕ, ∀ p : Context,
    let P := rounds p * (A*((tag_ p).length+1)^e)
    ∃ t ≤ P, FileCall.Returns D o (Fields.word (tag_ p)) (Fields.word (truth p)) t P := by
  obtain ⟨J,j,B,b,local_⟩ := worker.computes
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
    simp only [box,payload,List.length_cons,state,NativeDfsLeaf.Product.pair_size,size]
    have cap := degree_le p
    dsimp only [n,L]; omega
  have one_ (h : ℕ) (small : h<N) : ∃ t ≤ base n, FileCall.Returns J j (Fields.word (true::box p h))
      (Fields.word (true::box p (h+1))) t (base n) := by
    let job : Job := ⟨p,h,small⟩
    obtain ⟨t,ct,ok⟩ := local_ job
    have total : B*((input job).length+1)^b ≤ base n := by
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
      change (true::box p h).length+1 ≤ L n+2
      rw [List.length_cons]; have := room h small.le; omega
    exact ⟨t,ct.trans total,space_mono ok total⟩
  let S := N*(116*(L n+1)+28*base n+10)+N+2
  obtain ⟨t,ct,collected⟩ := run_all J j N (L n) (base n) (base n) (previous p) (state p) pos room one_
  have eq_ : bytes N (previous p) = truth p := rfl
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

end Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table

#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Slice.Table.emits
