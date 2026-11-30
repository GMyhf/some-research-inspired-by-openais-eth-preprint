import Paper7.CircuitOracleUnaryLanguage

/-! Each marked raw address in the completed C5 oracle comes from one
precise finite stage. The row lengths at distinct stages strictly
increase, and the self-delimiting tag identifies the unary row and its
unique possible witness even among strings of different lengths. -/
namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Probes

def installed (a : Exponent) (s : ℕ) := probe (table a s) (name a s) (witness a s) (work a s)

theorem origin (a : Exponent) (s : ℕ) (v : Raw) (yes : table a s v=true) :
    ∃i<s,v=installed a i := by
  induction s with
  | zero => contradiction
  | succ s ih =>
    by_cases eq : v=installed a s
    · exact ⟨s,Nat.lt_succ_self _,eq⟩
    · have miss : v≠probe (table a s) (name a s) (witness a s) (work a s) := eq
      have old : table a s v=true := by simpa [table,patch,miss] using yes
      obtain ⟨i,small,placed⟩ := ih old
      exact ⟨i,by omega,placed⟩

theorem full_origin (a : Exponent) (v : Raw) (yes : completed a v=true) : ∃s,v=installed a s := by
  obtain ⟨s,_,eq⟩ := origin a _ v yes
  exact ⟨s,eq⟩

theorem names_strict (a : Exponent) : StrictMono (fun s => (name a s).length) := by
  intro i j earlier
  have first := fit a i
  change (name a i).length<(name a j).length
  have chain : limit a (i+1)≤limit a j := mono a (Nat.succ_le_of_lt earlier)
  have newer := row_late a j
  omega

theorem one_row (a : Exponent) (v u w : Word) (left : completed a (v,u)=true)
    (right : completed a (v,w)=true) : u=w := by
  obtain ⟨i,A⟩ := full_origin a _ left
  obtain ⟨j,B⟩ := full_origin a _ right
  have same : name a i=name a j := (congrArg Prod.fst A).symm.trans (congrArg Prod.fst B)
  have ij := (names_strict a).injective (congrArg List.length same)
  subst j
  exact congrArg Prod.snd (A.trans B.symm)

theorem tagged (a : Exponent) (k : ℕ) (v y : Word)
    (positive : completed a (Fields.natField k++v,y)=true) :
    ∃s,k=power s ∧ v=List.replicate (N a s) true ∧ y.length=(N a s)^k := by
  obtain ⟨s,eq⟩ := full_origin a _ positive
  have rowName : Fields.natField k++v=Fields.natField (power s)++List.replicate (N a s) true :=
    congrArg Prod.fst eq
  have parse := congrArg Fields.readNat rowName
  rw [Fields.read_field,Fields.read_field,Option.some.injEq,Prod.mk.injEq] at parse
  refine ⟨s,parse.1,parse.2,?_⟩
  have width := congrArg (fun p : Raw => p.2.length) eq
  change y.length=(Stage.Coding.bits _ _).length at width
  rw [Stage.Coding.bits_length] at width
  simpa only [witness,parse.1] using width

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.one_row
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.tagged
