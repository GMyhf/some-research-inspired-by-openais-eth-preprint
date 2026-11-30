import Paper7.WordClassBooleanOriginal
import Paper7.WordClassBooleanPrice
import Paper7.ReductionPolynomialSize

namespace Paper7.WordClass

open WordSimulation WordSimulation.MultiTape ReductionLanguages

abbrev Bits (n : ℕ) := Fin n→Bool
abbrev Promise := (n : ℕ)→Bits n→Prop
abbrev FunctionFamily (q : ℕ→ℕ) := (n : ℕ)→Bits n→Bits (q n)

def circuits (q : ℕ→ℕ) (on : Promise) (f : FunctionFamily q) : Prop :=
  ∃c : (n : ℕ)→Block (Fin n) (Fin (q n)),
    PolyBound (fun n=>n+q n+(c n).gates) ∧ ∀n x,on n x → (c n).run x=f n x

def words (q : ℕ→ℕ) (on : Promise) (f : FunctionFamily q) : Prop :=
  ∃d : ℕ→ProgramFile,∃T : ℕ→ℕ,∃shape : ∀n,(d n).outputs.length=q n,
    PolyBound (fun n=>n+q n+bytes (d n)+T n) ∧
    ∀n x,on n x → ∀i : Fin (q n),result (d n) x (T n) (i.cast (shape n).symm)=f n x i

def typedCircuit (d : ProgramFile) (n T : ℕ) (eq : d.outputs.length=q) : Block (Fin n) (Fin q) :=
  (compiled d n T).project fun i=>i.cast eq.symm

theorem forward_family {on : Promise} {f : FunctionFamily q} (source : words q on f) : circuits q on f := by
  obtain ⟨d,T,shape,small,computes⟩:=source
  let A := fun n=>n+q n+bytes (d n)+T n
  let p:=fun n=>width (d n)
  have wordsFit : PolyBound p := small.dominated (fun n=>by have h:=dimensions (d n); dsimp only [p];omega)
  have scale : PolyBound (fun n=>Native.limit (p n)) := by
    have c:=((PolyBound.constant 120).mul ((wordsFit.add (PolyBound.constant 1)).pow 2)).mul (wordsFit.add (PolyBound.constant 1))
    exact c.dominated (fun n=>by unfold Native.limit
                                 apply Nat.mul_le_mul_left
                                 exact Nat.add_le_add_right (WeightedRaw.Addresses.width_le (p n)) _)
  have clock : PolyBound T := small.dominated (fun _=>by omega)
  have outer := ((PolyBound.constant 8).mul clock).mul (small.add (PolyBound.constant 1))
  have net : PolyBound (fun n=>(compiled (d n) n (T n)).gates) :=
    ((PolyBound.constant 2).add (outer.mul scale)).dominated (fun n=>by
      have h:=original_gate_bound (d n) n (T n)
      have le : bytes (d n)+n+T n+1≤n+q n+bytes (d n)+T n+1 := by omega
      exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) _))
  refine ⟨fun n=>typedCircuit (d n) n (T n) (shape n),?_,?_⟩
  · apply (small.add net).dominated
    intro n
    simp only [typedCircuit,Block.gates_project]
    omega
  · intro n x hx
    funext i
    exact (bit_output (d n) x (T n) _).trans (computes n x hx i)

theorem reverse_family {on : Promise} {f : FunctionFamily q} (source : circuits q on f) : words q on f := by
  obtain ⟨c,small,computes⟩:=source
  let d:=fun n=>asWord (c n)
  have shape (n) : (d n).outputs.length=q n := List.length_range
  have O : PolyBound q:=small.dominated (fun _=>by omega)
  have size : PolyBound (fun n=>bytes (d n)) := by
    let envelope := (small.add O).add (PolyBound.constant 5)
    apply ((PolyBound.constant 500).mul (envelope.pow 2)).dominated
    intro n
    have h:=raw_adapter_size n (q n) (Flat.Relative.body (c n)) (fun j:Fin (q n)=>n+(c n).gates+j.val)
    rw [Flat.Relative.length] at h
    have same : n+q n+((c n).gates+q n)+5=n+q n+(c n).gates+q n+5 := by omega
    rw [same] at h
    exact h
  refine ⟨d,fun _=>1,shape,(((PolyBound.identity.add O).add size).add (PolyBound.constant 1)),?_⟩
  intro n x yes i
  exact (reverse (c n) x i).trans (congrFun (computes n x yes) i)

theorem nonuniform (q : ℕ→ℕ) (on : Promise) (f : FunctionFamily q) :
    words q on f ↔ circuits q on f := ⟨forward_family,reverse_family⟩

/-- A total circuit-realizable extension is selected by the witnessing circuit
itself; only its agreement on the promised domain is required. -/
theorem promised_extension {f : FunctionFamily q} {on : Promise} (h : words q on f) :
    ∃g : FunctionFamily q,circuits q (fun _ _=>True) g ∧ ∀n x,on n x→g n x=f n x := by
  obtain ⟨c,small,hc⟩:=forward_family h
  exact ⟨fun n x=>(c n).run x,⟨c,small,fun _ _ _=>rfl⟩,hc⟩

end Paper7.WordClass
#print axioms Paper7.WordClass.nonuniform
#print axioms Paper7.WordClass.promised_extension
