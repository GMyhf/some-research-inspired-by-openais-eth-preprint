import SharpFixedCodeRoundtrip
import CanonicalCountWord
import Paper7.NativeDfsFiniteDispatch

namespace SharpETH.Fixed.CanonicalDispatch
noncomputable section
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpUpper.Canonical
open SharpETH.Output
open ZeroCanonical CodeNormalization

/-- The input formula is a proof/semantic witness, not a field on the
source tape. Every row and every literal is covered in both directions.
The execution consumes only the canonical bit word. -/
structure Input where
  n : ℕ
  rows : Rows
  F : Formula (Fin n)
  exactRows : entireCodeRelation n rows F

def src (i : Input) : List Bool := source i.n i.rows
def out (i : Input) : List Bool := countWord (sourceCount i.F)
def tag (i : Input) : Bool := decide (i.n=0)

theorem tag_prints : Prints src (fun i=>tag i :: src i) := by
  have reader : Prints src (fun i=>Paper7.NativeDfsControl.Files.tally i.n) :=
    prints_declared_count.reindex (fun i : Input=>(i.n,i.rows))
  have flag : Prints src (fun i=>[tag i]) := by
    apply (reader.ifEmpty (constant src [true]) (constant src [false])).congr
    intro i
    by_cases hz : i.n=0 <;> simp [Paper7.NativeDfsControl.Files.tally,tag,hz]
  exact (flag.append (copy src)).congr (fun _=>rfl)

theorem zero_out (i : Input) (h : i.n=0) : reply i.rows=out i := by
  rcases i with ⟨n,rows,F,compat⟩
  dsimp only at h
  subst n
  let ok := relation_legal 0 rows F compat
  have hf : F=decodeFormula 0 rows ok := relation_decodes_formula 0 rows F compat
  have hz : normalizedAtZero rows F := by
    rw [hf]
    exact normalized_zero_decoded rows ok
  rw [zero_reply_exact rows F hz]
  change oneBit (sourceCount F)=countWord (sourceCount F)
  rw [source_zero_count]
  split
  · have one_bits : (1 : ℕ).bits = [true] := by
      change (Nat.bit true 0).bits = [true]
      rw [Nat.bits_append_bit 0 true (fun _=>rfl)]
      simp [Nat.bits]
    simp [oneBit,countWord,one_bits]
  · rfl

abbrev ZeroInput := {i : Input // i.n=0}

theorem zero_real :
    Computes (fun i : ZeroInput=>src i.val) (fun i=>out i.val) := by
  obtain ⟨E,e,A,k,run⟩ := computes_zero_reply
  refine ⟨E,e,A,k,?_⟩
  intro i
  dsimp only
  have hs : src i.val=source 0 i.val.rows := by simp [src,i.property]
  rw [hs,←zero_out i.val i.property]
  exact run i.val.rows

/-- On a positive-variable input the selected positive solver and its exact
answer must be supplied via a real FileCall.Returns witness. The dispatcher
adds only polynomial work, and a maximum of the helper radius with the
routed solver radius plus polynomial overhead. Its zero branch requires
no positive call witness at all. -/
theorem selected_count (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a B b C c : ℕ,
      ∀ (i : Input) (t W : ℕ),
        (0 < i.n → FileCall.Returns D d (Fields.word (src i)) (Fields.word (out i)) t W) →
        let P:=A*((src i).length+1)^a
        let Q:=B*((src i).length+1)^b
        let U:=C*((src i).length+1)^c
        ∃ u ≤ P+1+Q+(if i.n=0 then U else t),
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) u
            (max P (Q+(if i.n=0 then U else W))) := by
  obtain ⟨E,e,C,c,zeroRun⟩ := zero_real
  let positive : Routine := ⟨D,d⟩
  let zero : Routine := ⟨E,e⟩
  obtain ⟨R,B,b,route⟩ := marked positive zero
  obtain ⟨Z,o,A,a,pre⟩ := forward tag_prints R.device R.out
  refine ⟨Z,o,A,a,B,b,C,c,?_⟩
  intro i t W hp
  dsimp only
  by_cases hz : i.n=0
  · obtain ⟨τ,hτ,run⟩ := zeroRun ⟨i,hz⟩
    change τ ≤ C*((src i).length+1)^c at hτ
    have rr : (if tag i then zero else positive).takes (src i) (out i) τ
          (C*((src i).length+1)^c) := by
      simpa only [tag,decide_eq_true hz,if_true] using run
    obtain ⟨q,hq,routed⟩ := route _ _ _ _ _ rr
    obtain ⟨u,hu,done⟩ := pre i (Fields.word (out i)) q _ routed
    simp only [if_pos hz]
    exact ⟨u,by omega,done⟩
  · have rr : (if tag i then zero else positive).takes (src i) (out i) t W := by
      simpa only [tag,decide_eq_false hz,if_false] using hp (Nat.pos_of_ne_zero hz)
    obtain ⟨q,hq,routed⟩ := route _ _ _ _ _ rr
    obtain ⟨u,hu,done⟩ := pre i (Fields.word (out i)) q _ routed
    simp only [if_neg hz]
    exact ⟨u,by omega,done⟩

#print axioms tag_prints
#print axioms zero_out
#print axioms zero_real
#print axioms selected_count
end
end SharpETH.Fixed.CanonicalDispatch


