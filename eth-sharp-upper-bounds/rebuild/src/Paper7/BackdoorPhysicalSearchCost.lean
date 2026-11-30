import Paper7.BackdoorPhysicalSourceFile

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
open Scan Search NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

theorem source_size (L:Input n r) (A:Support n) (b:ℕ):
    (input L A b).1=8*(n+r+(occurrences L).length+min b n+(payload L A).length+1):=by
  let s:=(occurrences L).length;let v:=values n r s (min b n);let xs:=payload L A
  change (RawFamily.file v xs).length*8=8*(n+r+s+min b n+xs.length+1)
  have head_:(RawFamily.header v 4 le_rfl).length=n+r+s+min b n:=by
    simp only [RawFamily.header,List.length_append,List.length_replicate,List.length_nil,Nat.zero_add]
    rfl
  simp only [RawFamily.file,List.length_append,List.length_map,List.length_cons,List.length_nil,head_];omega

def dimension (L:Input n r):ℕ:=n+r+(occurrences L).length+1
theorem file_bound (L:Input n r) (A:Support n) (b:ℕ):(input L A b).1+1≤80*(dimension L)^2:=by
  let s:=(occurrences L).length;let N:=dimension L
  have nn:n≤N:=by change n≤n+r+s+1;omega
  have rr:r≤N:=by change r≤n+r+s+1;omega
  have ss:s≤N:=by change s≤n+r+s+1;omega
  have positive:1≤N:=by change 1≤n+r+s+1;omega
  have atLeast:N≤N*N:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N positive
  have pr:=Nat.mul_le_mul ss rr;have pn:=Nat.mul_le_mul ss nn
  have h:=min_le_right b n
  rw [source_size,payload_length,pow_two]
  change 8*(n+r+s+min b n+(n+(s*r+s*n))+1)+1≤80*(N*N);omega

def QuadraticBranches (L:Input n r) (B:Support n):Prop:=
  ∀j z,z⊆B → NormalBarrier.degreeAtMost 2 (Backdoor.branch (Backdoor.coeff (supports L) j) B z)
theorem branches (L:Input n r) (B:Support n):Low L B ↔ QuadraticBranches L B:=by
  rw [QuadraticBranches,←Backdoor.explicit_hit,Backdoor.hit_iff];constructor
  · intro small U mem
    obtain ⟨j,_,incl⟩:=Finset.mem_biUnion.mp mem;exact small j U (List.mem_toFinset.mp incl)
  · intro low j U inc
    exact low U (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr inc⟩)

theorem search_file:
    ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{n r:ℕ} (L:Input n r) (A:Support n) (b:ℕ),
      let x:=input L A b;let space:=K*(dimension L)^e
      ∃t,∃s:State n,t≤3^(min b n)*space ∧ NativeDfsReplayExport.Saved job srcLayout.live width D o x t space (record s) ∧
        (s.1=true ↔ ∃B:Support n,B⊆A ∧ B.card≤b ∧ QuadraticBranches L B) ∧
        (s.1=true → s.2⊆A ∧ s.2.card≤b ∧ QuadraticBranches L s.2):=by
  obtain ⟨D,o,K,e,run_⟩:=machine
  refine ⟨D,o,K*80^e,2*e,?_⟩;intro n r L A b;let x:=input L A b;let N:=dimension L
  have price:K*(x.1+1)^e≤(K*80^e)*N^(2*e):=by
    have bound:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (file_bound L A b) e)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc] at bound;exact bound
  obtain ⟨t,s,clock,saved,status,found⟩:=run_ L A b
  refine ⟨t,s,clock.trans (Nat.mul_le_mul_left _ price),?_,?_,?_⟩
  · obtain ⟨all_,halt,home,file⟩:=saved;refine ⟨?_,halt,home,file⟩;intro u hu q
    have used:=all_ u hu q
    have larger:((K*(x.1+1)^e:ℕ):ℤ)≤(((K*80^e)*N^(2*e):ℕ):ℤ):=by exact_mod_cast price
    exact ⟨(neg_le_neg larger).trans used.1,used.2.trans larger⟩
  · apply status.trans;exact exists_congr fun B=>and_congr_right fun _=>and_congr_right fun _=>branches L B
  · intro yes;obtain ⟨perm,sz,low⟩:=found yes;exact ⟨perm,sz,(branches L s.2).mp low⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.search_file
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.branches
