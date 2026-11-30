import Paper7.NativeDfsBatchSource
import Paper7.NativePublicBinaryFiles
import Paper7.NativePublicNumberFiles
import Paper7.NativeDfsFileTerms
import Paper7.NativeDfsOriginalIncidences

/-! Same-run native record and graph-bank printers once occurrence owners
have been computed. The owners are not free inputs of the final task. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open Paper7.ReductionLanguages hiding pair
open Paper7.NativeDfsActive Paper7.NativeDfsActive.History
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

private theorem cap_pair (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  simp [pair, Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    Paper7.CircuitLanguages.Fields.unary]
  omega

private theorem size_clog (x : Nat) : x.size = Nat.clog 2 (x+1) := by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have hh := Nat.le_pow_clog (b:=2) (by decide) (x+1)
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    exact Nat.size_le.mp (Nat.le_refl x.size)

theorem size_from {I : Type} (src : I → Word) (n : I → Nat)
    (number : Prints src (fun i=>tally (n i))) :
    Prints src (fun i=>tally ((n i).size)) := by
  let t : Term 1 := (Term.var 0).plus (.constant 1)
  let vals : I → Fin 1 → Nat := fun i _=>n i
  have args (j : Fin 1) : Prints src (fun i=>tally (vals i j)) := number
  have succ : Prints src (fun i=>tally (n i+1)) := by
    apply (term src (by decide) vals args t).congr
    intro i
    simp [t,vals,Term.plus,Term.eval,Bin.eval]
  exact (NativePublicNumbers.logarithm_from src (fun i=>n i+1) (fun _=>Nat.zero_lt_succ _) succ).congr
    (fun i=>congrArg tally (size_clog (n i)).symm)

theorem binary_endpoint_row {I : Type} (src : I → Word) (LV RV x y : I → Nat)
    (validX : ∀ i, x i < LV i) (validY : ∀ i, y i < RV i)
    (leftCount : Prints src (fun i=>tally (LV i)))
    (rightCount : Prints src (fun i=>tally (RV i)))
    (left : Prints src (fun i=>tally (x i)))
    (right : Prints src (fun i=>tally (y i))) :
    Prints src (fun i=>CircuitEncoding.Code.field (LV i).size (x i) ++
      (CircuitEncoding.Code.field (RV i).size (y i) ++ [false,false])) := by
  have l := NativePublicNumbers.binary_from src (fun i=>(LV i).size) x
      (fun i=>(validX i).trans (Nat.size_le.mp le_rfl)) (size_from src LV leftCount) left
  have r := NativePublicNumbers.binary_from src (fun i=>(RV i).size) y
      (fun i=>(validY i).trans (Nat.size_le.mp le_rfl)) (size_from src RV rightCount) right
  exact l.append (r.append (constant src [false,false]))

/-- Uniform ordinary indexed collector. The repeated callback really receives
one freshly maintained unary row index; no intermediate row oracle, all at
bounded polynomial time/visited space in the encoded context. -/
theorem collect_rows {I : Type} (ctx : I → Word) (N : I → Nat) (row : I → Nat → Word)
    (pos : ∀ i, 0<N i)
    (callback : Computes (fun z : Σ i : I, Fin (N i)=>pair (ctx z.1) (tally z.2.val))
      (fun z=>row z.1 z.2.val)) :
    Computes (fun i=>pair (ctx i) (tally (N i)))
      (fun i=>NativeDfsBatch.collected (row i) (N i)) := by
  obtain ⟨H,h,hs⟩ := callback.size_bound
  obtain ⟨D,o,A,a,one⟩ := callback
  obtain ⟨Z,z,C,c,run⟩ := NativeDfsBatch.ordinary D o
  let R := fun n : Nat => A*(3*(n+1)+1)^a
  let U := fun n : Nat => H*(3*(n+1)+1)^h
  let P := fun n : Nat => C*(n+(n+1)*U n+1)^c
  have fee : PolyBound (fun n=> (n+2)*(P n+28*R n)+P n+16*R n) := by
    dsimp only [P,U,R]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|
      apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,pay⟩ := fee
  refine ⟨Z,z,B,b,?_⟩
  intro i
  let problem : NativeDfsBatch.Problem := ⟨ctx i,N i⟩
  let n := problem.source.length
  have c1 : (ctx i).length ≤ n := by
    simp [n,problem,NativeDfsBatch.Problem.source,cap_pair,tally]
    omega
  have c2 : N i ≤ n+1 := by
    simp [n,problem,NativeDfsBatch.Problem.source,cap_pair,tally]
    omega
  have width (j : Nat) (hj : j<N i) : (pair (ctx i) (tally j)).length+1 ≤ 3*(n+1)+1 := by
    simp only [cap_pair,tally,List.length_replicate]
    omega
  have entries (j : Nat) (hj : j<problem.N) : ∃ t≤R n, FileCall.Returns D o
      (Fields.word (pair problem.context_ (tally j))) (Fields.word (row i j)) t (R n) := by
    obtain ⟨t,ht,ret⟩ := one ⟨i,⟨j,hj⟩⟩
    have hp := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (width j hj) a)
    exact ⟨t,ht.trans hp,space_mono ret hp⟩
  have oneLen (j : Nat) (hj : j<N i) : (row i j).length ≤ U n :=
    (hs ⟨i,⟨j,hj⟩⟩).trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (width j hj) h))
  have allLen :
      (NativeDfsBatch.collected (row i) (N i)).length ≤ (n+1)*U n := by
    unfold NativeDfsBatch.collected
    have help (l : List Nat) (s : ∀ j∈l,j<N i) :
        (l.flatMap (row i)).length ≤ l.length*U n := by
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
        exact (Nat.add_le_add (oneLen j (s j (by simp))) (ih (fun a ha=>s a (by simp [ha])))).trans
          (by rw [Nat.add_comm])
    have q := help (List.range (N i)) (fun j hj=>List.mem_range.mp hj)
    rw [List.length_range] at q
    exact q.trans (Nat.mul_le_mul_right _ c2)
  obtain ⟨t,ht,ret⟩ := run problem (row i) (R n) (R n) (pos i) entries
  have pcap : C*(n+(NativeDfsBatch.collected (row i) (N i)).length+1)^c ≤ P n := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  change t ≤ (N i+1)*(C*(n+(NativeDfsBatch.collected (row i) (N i)).length+1)^c+28*R n) at ht
  have h₀ : t ≤ (n+2)*(P n+28*R n) := ht.trans
    (Nat.mul_le_mul (by omega) (Nat.add_le_add_right pcap _))
  refine ⟨t,?_ ,space_mono ret ?_⟩
  · change t ≤ B*(n+1)^b
    have h1:=pay n
    dsimp only at h1
    omega
  · change C*(n+(NativeDfsBatch.collected (row i) (N i)).length+1)^c+16*R n ≤ B*(n+1)^b
    have h1:=pay n
    dsimp only at h1
    omega

theorem native_raw_assemble {I : Type} (source : I → Word) (job : I → Raw.Input)
    (field : ∀ j : Fin 5, Prints source (fun i=>tally ((job i).numbers j)))
    (edgeBank : Computes source (fun i=>(job i).g.graph.raw))
    (desc : Computes source (fun i=>(job i).g.descriptor)) :
    Computes source (fun i=>(job i).source) := by
  exact (tuple_written source (fun i=>(job i).numbers) field).computes.both
    (edgeBank.both desc)

#print axioms size_from
#print axioms binary_endpoint_row
#print axioms collect_rows
#print axioms native_raw_assemble
end
end SharpETH.Fixed.Producer
