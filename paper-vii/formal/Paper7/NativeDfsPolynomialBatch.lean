import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsBatchSource

/-! A polynomial number of actual variable-length file replies is
collected by the fixed ordinary batch controller. The output size is
bounded by real reply runs, including their occupied zero cells. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsBatch CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem collected_bound (xs:ℕ→Word) (N K:ℕ) (each:∀j<N,(xs j).length≤K):
    (collected xs N).length≤N*K:=by
  induction N with
  | zero=>simp only [collected,List.range_zero,List.flatMap_nil,List.length_nil,Nat.zero_mul,le_refl]
  | succ N ih=>
    rw [next,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj=>each j (Nat.lt_succ_of_lt hj))) (each N (Nat.lt_succ_self N))

theorem Computes.batch {α:Type u} (ctx:α→Word) (N:α→ℕ) (xs:α→ℕ→Word)
    (positive:∀x,0<N x)
    (query:Computes (fun q:Σx,Fin (N x)=>pair (ctx q.1) (tally q.2.val)) (fun q=>xs q.1 q.2.val)):
    Computes (fun x=>pair (ctx x) (tally (N x))) (fun x=>collected (xs x) (N x)):=by
  obtain ⟨D,d,A,a,call_⟩:=query
  obtain ⟨Z,z,B,b,collect⟩:=NativeDfsBatch.ordinary D d
  let T:=fun n=>A*(3*n+2)^a
  let L:=fun n=>n*(3*n+1+T n)
  let Q:=fun n=>B*(n+L n+1)^b
  have fee:PolyBound (fun n=>(n+1)*(Q n+28*T n)+Q n+16*T n):=by
    dsimp only [Q,L,T]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  refine ⟨Z,z,C,c,?_⟩
  intro x
  let p:Problem:=⟨ctx x,N x⟩
  let n:=p.source.length
  have size:n=2*(ctx x).length+N x+1:=by
    rw [show n=(pair (ctx x) (tally (N x))).length from rfl,NativeDfsLeaf.Product.pair_size]
    simp only [tally,List.length_replicate]
  have fields:(ctx x).length≤n ∧ N x≤n:=by omega
  have calls (j:ℕ) (hj:j<N x):∃u≤T n,FileCall.Returns D d
      (Fields.word (pair (ctx x) (tally j))) (Fields.word (xs x j)) u (T n):=by
    obtain ⟨u,hu,ok⟩:=call_ ⟨x,⟨j,hj⟩⟩
    have small:(pair (ctx x) (tally j)).length+1≤3*n+2:=by
      rw [NativeDfsLeaf.Product.pair_size]
      simp only [tally,List.length_replicate]
      omega
    have cap:A*((pair (ctx x) (tally j)).length+1)^a≤T n:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left small a)
    exact ⟨u,hu.trans cap,space_mono ok cap⟩
  have length_ (j:ℕ) (hj:j<N x):(xs x j).length≤3*n+1+T n:=by
    obtain ⟨u,hu,ok⟩:=calls j hj
    have len:=returned_length ok
    rw [NativeDfsLeaf.Product.pair_size] at len
    simp only [tally,List.length_replicate] at len
    omega
  have output:(collected (xs x) (N x)).length≤L n:=
    (collected_bound (xs x) (N x) _ length_).trans (Nat.mul_le_mul_right _ fields.2)
  obtain ⟨u,hu,ok⟩:=collect p (xs x) (T n) (T n) (positive x) calls
  have local_:B*(n+(collected (xs x) (N x)).length+1)^b≤Q n:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have time:u≤(n+1)*(Q n+28*T n):=
    hu.trans (Nat.mul_le_mul (Nat.add_le_add_right fields.2 1) (Nat.add_le_add_right local_ _))
  have total:(n+1)*(Q n+28*T n)+Q n+16*T n≤C*(n+1)^c:=pay n
  refine ⟨u,?_,space_mono ok ?_⟩
  · change u≤C*(n+1)^c
    omega
  · change B*(n+(collected (xs x) (N x)).length+1)^b+16*T n≤C*(n+1)^c
    omega

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.Computes.batch
