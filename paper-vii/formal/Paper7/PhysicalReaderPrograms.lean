import Paper7.PhysicalReaderCombinators
import Paper7.FinitePrecisionIndexedPrograms

/-! Read a dependent predecessor-indexed program without copying its
already read suffix. Instruction tags ensure its declared length is no
larger than its printed instruction area. -/
namespace Paper7.PhysicalReader
open BitStream SharedCircuit WeightedRaw.Reader

def program {G:ℕ→Type} (r:∀n,Tape→Run (G n)) : (n:ℕ)→Tape→Run (Program G n)
  | 0=>via unit (emptyEquiv G)
  | n+1=>via (pair (r n) (program r n)) (stepEquiv G n)

theorem program_work {G:ℕ→Type} (c:∀n,Codec (G n)) (r:∀n,Tape→Run (G n)) (C:ℕ)
    (good:∀n,Bound (c n) (r n) C) (n N:ℕ) (p:Program G n) (tail:Tape)
    (cap:(BitStream.program c n).size p+tail.length≤N) :
    ∃t,program r n ((BitStream.program c n).put p tail)=(some (p,tail),t) ∧
      t≤(C+3)*((BitStream.program c n).size p+n+1)*(N+1) := by
  induction p with
  | empty=>
    refine ⟨2,rfl,?_⟩
    change 2≤(C+3)*(0+0+1)*(N+1);nlinarith
  | @push n p g ih=>
    have ca:(c n).size g+((BitStream.program c n).put p tail).length≤N:=by
      rw [Codec.length_put]
      change (c n).size g+(BitStream.program c n).size p+tail.length≤N at cap
      omega
    have cb:(BitStream.program c n).size p+tail.length≤N:=by
      change (c n).size g+(BitStream.program c n).size p+tail.length≤N at cap
      omega
    obtain ⟨u,hu,bu⟩:=good n N g ((BitStream.program c n).put p tail) ca
    obtain ⟨v,hv,bv⟩:=ih cb
    refine ⟨u+v+3,?_,?_⟩
    · change via (pair (r n) (program r n)) (stepEquiv G n)
        ((c n).put g ((BitStream.program c n).put p tail))=_
      simp [via,pair,hu,WeightedRaw.Reader.bind,hv,map,stepEquiv]
      omega
    · change u+v+3≤(C+3)*((c n).size g+(BitStream.program c n).size p+(n+1)+1)*(N+1)
      nlinarith

theorem program_bound {G:ℕ→Type} (c:∀n,Codec (G n)) (r:∀n,Tape→Run (G n)) (C:ℕ)
    (good:∀n,Bound (c n) (r n) C) (positive:∀n g,1≤(c n).size g) (n:ℕ) :
    Bound (BitStream.program c n) (program r n) (2*(C+3)) := by
  intro N p tail cap
  have lower:n≤(BitStream.program c n).size p:=by
    clear cap tail N
    induction p with
    | empty=>exact le_rfl
    | @push n p g ih=>
      change n+1≤(c n).size g+(BitStream.program c n).size p
      have h:=positive n g;omega
  obtain ⟨t,ht,hb⟩:=program_work c r C good n N p tail cap
  refine ⟨t,ht,hb.trans ?_⟩
  have h:(BitStream.program c n).size p+n+1≤2*((BitStream.program c n).size p+1):=by omega
  calc
    _≤(C+3)*(2*((BitStream.program c n).size p+1))*(N+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _=_:=by ring

def dag {G:ℕ→Type} (r:∀n,Tape→Run (G n)) : Tape→Run (BitStream.File G) :=
  sigma WeightedRaw.Reader.header (fun n=>pair (program r n) (addr n))

theorem dag_bound {G:ℕ→Type} (c:∀n,Codec (G n)) (r:∀n,Tape→Run (G n)) (C:ℕ)
    (good:∀n,Bound (c n) (r n) C) (positive:∀n g,1≤(c n).size g) :
    Bound (BitStream.dag c) (dag r) (2*(C+3)+13) := by
  have h:=sigma_bound BitStream.header (fun n=>(BitStream.program c n).pair (address n))
    WeightedRaw.Reader.header (fun n=>pair (program r n) (addr n)) 4 (2*(C+3)+5+2)
    header_bound (fun n=>pair_bound _ _ _ _ _ _ (program_bound c r C good positive n) (addr_bound n))
  convert h using 1; omega
end Paper7.PhysicalReader
#print axioms Paper7.PhysicalReader.dag_bound
