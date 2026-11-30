import HighRankMachineFrame
import HighRawBranchRun
import Paper7.NativeDfsMeasuredIteration

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.ReductionLanguages
open SharpETH.Compact
open SharpUpper.Canonical (encodeList pair_length)
set_option autoImplicit false
set_option warningAsError true

theorem rank_step (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ A a C c B b : ℕ,
      ∀ (p : Position) (t W : ℕ),
        FileCall.Returns D d (Fields.word (branchFor p).request) (Fields.word (branchFor p).answer) t W →
        let Q := A*((branchFor p).rawInput.length+1)^a
        let R := C*((branchFor p).input.length+(branchFor p).answer.length+1)^c
        let S := B*((stateIn p).length+(branchFor p).output.length+1)^b
        ∃ u≤S+Q+1+R+t,
          FileCall.Returns M o (Fields.word (stateIn p)) (Fields.word (stateOut p)) u
            (S+max Q (R+W)) := by
  obtain ⟨Z,z,A,a,C,c,raw⟩ := raw_branch_run D d
  obtain ⟨M,o,B,b,run⟩ := callback print_branch_input advance_after_reply Z z
  refine ⟨M,o,A,a,C,c,B,b,?_⟩
  intro p t W contract
  obtain ⟨v,hv,one⟩ := raw (branchFor p) t W contract
  obtain ⟨u,hu,out⟩ := run p v _ one
  exact ⟨u,by dsimp only at *;omega,out⟩

private theorem raw_input_size (p : Position) :
    (branchFor p).rawInput.length+1 ≤ 12*(p.1.static.length+1) := by
  simp only [BranchCall.rawInput,BranchCall.word,branchFor,Query.raw,Query.static,
    exact_pair_length,NativeHighTerm.mask,List.length_ofFn,lowBits_length]
  omega

private theorem state_size (q : Query) (i : ℕ) :
    (q.state i).length ≤ 6*(q.static.length+1) := by
  rw [state_length]
  have width := Paper7.NativePhysicalSlots.count (flags q)
  change Width q ≤ q.n at width
  simp only [Query.static,exact_pair_length,List.length_ofFn]
  omega

/-- A fixed ordinary streaming scheduler once the dense mode kernel's
only external law is a real physical count return. Physical input
contains original padded query bytes plus one rank and one accumulator;
it contains no branch list, answers, or unary rank budget. -/
theorem ordinary_branch_loop (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ B b : ℕ,
      ∀ (q : Query) (T W : ℕ),
      (∀ i : Fin (2^Width q), ∃ t≤T,
        FileCall.Returns D d (Fields.word (branchFor ⟨q,i⟩).request)
          (Fields.word (branchFor ⟨q,i⟩).answer) t W) →
      let P := B*(q.static.length+1)^b
      ∃ u≤P+2^q.H.card*(P+28*T),
        FileCall.Returns M o (Fields.word (q.state 0))
          (Fields.word (pair q.static (pair (packRank q (2^Width q))
            (lowBits (q.n+1) q.sourceCount)))) u (P+16*W) := by
  obtain ⟨K,k,A,a,C,c,F,f,step_⟩ := rank_step D d
  obtain ⟨J,j,H,h,loop_⟩ := bounded K k
  obtain ⟨G,g,boundedReq⟩ := raw_prepare.size_bound
  let PrepBudget := fun x => A*(12*(x+1))^a
  let BranchBudget := fun x => C*(G*(12*(x+1))^g+2*(x+1)+1)^c
  let OuterBudget := fun x => F*(9*(x+1)+1)^f
  let PerStep := fun x => OuterBudget x+PrepBudget x+1+BranchBudget x
  let Radius := fun x => 6*(x+1)
  let Fixed := fun x => H*(Radius x+1)^h
  obtain ⟨B,b,covers⟩ : PolyBound (fun x =>
      Fixed x + 16*PerStep x + 116*(Radius x+1)+28*PerStep x) := by
    dsimp [Fixed,Radius,PerStep,OuterBudget,PrepBudget,BranchBudget]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  refine ⟨J,j,B,b,?_⟩
  intro q T W ready
  let s := q.static.length
  let L := Radius s
  let Q := PerStep s
  let M := 2^Width q
  have each (i : ℕ) (hi : i < M) : ∃ u≤Q+T,
      FileCall.Returns K k (Fields.word (false::q.state i))
        (Fields.word (decide (i+1=M)::q.state (i+1))) u (Q+W) := by
    let p : Position := ⟨q,⟨i,hi⟩⟩
    obtain ⟨t,ht,arr⟩ := ready p.2
    obtain ⟨u,hu,run⟩ := step_ p t W arr
    have R := raw_input_size p
    have req : (branchFor p).input.length ≤ G*(12*(s+1))^g :=
      (boundedReq (branchFor p)).trans
        (Nat.mul_le_mul_left G (Nat.pow_le_pow_left R g))
    have word : (branchFor p).answer.length=q.n+1 := by simp [BranchCall.answer,branchFor,lowBits_length,p]
    have out : (branchFor p).output.length=q.n+1 := by simp [BranchCall.output,branchFor,lowBits_length,p]
    have n : q.n≤s := by simp [s,Query.static,exact_pair_length];omega
    have fwidth : (stateIn p).length≤L+1 := by
      have z := state_size q i
      simpa [stateIn,L,Radius,s] using z
    have b1 : A*((branchFor p).rawInput.length+1)^a≤PrepBudget s :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left R a)
    have b2 : C*((branchFor p).input.length+(branchFor p).answer.length+1)^c≤BranchBudget s := by
      change C*((branchFor p).input.length+(branchFor p).answer.length+1)^c ≤
        C*(G*(12*(s+1))^g+2*(s+1)+1)^c
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) c)
    have b3 : F*((stateIn p).length+(branchFor p).output.length+1)^f≤OuterBudget s := by
      change (stateIn p).length ≤ 6*(s+1)+1 at fwidth
      exact Nat.mul_le_mul_left F (Nat.pow_le_pow_left (by omega) f)
    refine ⟨u,?_,space_mono run ?_⟩
    · change u ≤ OuterBudget s+PrepBudget s+1+BranchBudget s+T
      omega
    · have mx :
          max (A*((branchFor p).rawInput.length+1)^a)
              (C*((branchFor p).input.length+(branchFor p).answer.length+1)^c+W) ≤
            PrepBudget s+1+BranchBudget s+W :=
          max_le (by omega) (by omega)
      have z := Nat.add_le_add b3 mx
      change _ ≤ OuterBudget s+PrepBudget s+1+BranchBudget s+W
      omega
  obtain ⟨u,hu,done_⟩ := loop_ M q.state L (Q+T) (Q+W) (by positivity)
    (fun i _=>state_size q i) each
  have cap := covers s
  change Fixed s + 16*PerStep s + 116*(Radius s+1) + 28*PerStep s ≤ B*(s+1)^b at cap
  have scale : 2^q.H.card = M := by dsimp [M];rw [width_eq_card]
  refine ⟨u,?_,?_⟩
  · rw [scale]
    change u≤B*(s+1)^b+M*(B*(s+1)^b+28*T)
    change u≤Fixed s+M*(116*(Radius s+1)+28*(PerStep s+T)) at hu
    rw [Nat.mul_add]
    have nonlin : M*(116*(Radius s+1)+28*PerStep s)≤M*(B*(s+1)^b) :=
      Nat.mul_le_mul_left _ (by omega)
    have eq : 116*(Radius s+1)+28*(PerStep s+T)=(116*(Radius s+1)+28*PerStep s)+28*T := by ring
    rw [eq,Nat.mul_add] at hu
    omega
  · have space : Fixed s+16*(Q+W)≤B*(s+1)^b+16*W := by dsimp [Q];omega
    have out := space_mono done_ space
    unfold Query.state at out
    dsimp [M] at out
    rw [rankCount_total] at out
    exact out

#print axioms rank_step
#print axioms ordinary_branch_loop
end SharpETH.HighLaunch
