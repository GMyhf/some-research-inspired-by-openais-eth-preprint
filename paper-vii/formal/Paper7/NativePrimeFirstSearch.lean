import Paper7.NativePrimeLogarithm

namespace Paper7.NativePrimeLogarithm

theorem first_some (p:ℕ→Bool) (n x:ℕ):
    (List.range n).find? p=some x ↔ x<n ∧ p x=true ∧ ∀y<x,p y=false:=by
  rw [List.find?_eq_some_iff_getElem]
  simp only [List.length_range,List.getElem_range,Bool.not_eq_eq_eq_not,Bool.not_true]
  constructor
  · rintro ⟨yes,i,hi,rfl,old⟩;exact ⟨hi,yes,old⟩
  · rintro ⟨small,yes,old⟩;exact ⟨yes,x,small,rfl,old⟩

theorem first_value (p:ℕ→Bool) (n x:ℕ) (small:x<n) (some_:∃y<n,p y=true):
    (p x=true ∧ ∀y<x,p y=false) ↔ x=((List.range n).find? p).getD 0:=by
  have nonempty:((List.range n).find? p).isSome:=by
    obtain ⟨y,hy,yes⟩:=some_
    exact List.find?_isSome.mpr ⟨y,List.mem_range.mpr hy,yes⟩
  cases h:(List.range n).find? p with
  | none=>simp [h] at nonempty
  | some z=>
    simp only [Option.getD_some]
    have hz: z<n ∧ p z=true ∧ ∀y<z,p y=false:=(first_some p n z).mp h
    constructor
    · intro hits
      exact Option.some.inj (((first_some p n x).mpr ⟨small,hits⟩).symm.trans h)
    · intro eq;subst x;exact hz.2

theorem generator_first (q g:ℕ) (prime:q.Prime) (small:g<q):
    (acceptable q g=true ∧ ∀u<g,acceptable q u=false) ↔ g=generator q:=by
  obtain ⟨z,pos,bound,hit⟩:=exists_generator q prime
  exact first_value (acceptable q) q g small ⟨z,bound,by simp [acceptable,pos,hit]⟩

theorem logarithm_first (q g a e:ℕ) (cover:covers q g=true) (pos:0<a) (small:a<q) (ex:e<q-1):
    (power q g e=a ∧ ∀u<e,power q g u≠a) ↔ e=logarithm q g a:=by
  have found:∃u<q-1,decide (power q g u=a)=true:=by
    obtain ⟨u,hu,eq⟩:=(covered q g).mp cover a pos small
    exact ⟨u,hu,by simp [eq]⟩
  simpa only [decide_eq_true_eq,decide_eq_false_iff_not] using
    first_value (fun u=>decide (power q g u=a)) (q-1) e ex found

end Paper7.NativePrimeLogarithm
#print axioms Paper7.NativePrimeLogarithm.first_value
