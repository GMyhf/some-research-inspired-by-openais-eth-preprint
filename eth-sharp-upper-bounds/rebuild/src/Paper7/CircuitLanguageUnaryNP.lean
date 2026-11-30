import Paper7.CircuitLanguageShortWitness

/-! The actual short unary language is NP in the original paired
multitape model. Both exponents are fixed before the input. Soundness
includes every malformed description and every candidate certificate. -/
namespace Paper7.CircuitLanguages.Unary
open Relativized Counter WordSimulation.MultiTape ReductionLanguages Preparation

theorem short_NP (L : Language) (hyp : NP L) (k : ℕ) : NP (language L k) := by
  obtain ⟨V,c,p,exists_iff⟩ := hyp
  obtain ⟨h,b,clock⟩ := UnarySession.total_poly V k c p
  obtain ⟨C,e,width⟩ := (UnaryClock.polynomial k c p).2.2
  let D := UnarySession.machine V k c p
  have halts : HaltsWithin D (fun N=>h*(N+1)^b) := by
    intro x
    obtain ⟨t,bound,done⟩ := UnarySession.halts V k c p x
    exact ⟨t,bound.trans (clock x.1),done⟩
  refine ⟨⟨D,h,b,halts⟩,C,e,?_⟩
  intro x
  let q := Fields.bits x
  let n := UnaryPreparation.number k q
  let m := UnaryPreparation.count c p n
  let W := C*(x.1+1)^e
  let src := Fields.word (source n)
  have length : src.1=n := by simp [src,Fields.word,source]
  have fits : m≤W := ((UnaryClock.budget k c p q [] x.1 (by simp [q,Fields.bits])).2.2).trans (width x.1)
  have accepts : L src↔∃z : Fin m→Bool,Accepts V.decider (pair src z) := by
    have size : c*(src.1+1)^p=m := congrArg (fun j=>c*(j+1)^p) length
    exact (exists_iff src).trans (congrArg (fun v : ℕ=>∃z : Fin v→Bool,Accepts V.decider (pair src z)) size).to_iff
  apply (ShortWitness.semantic L k x).trans
  constructor
  · rintro ⟨valid,member⟩
    obtain ⟨z,accept⟩ := accepts.mp member
    obtain ⟨w,whole⟩ := ShortWitness.padded fits z
    refine ⟨w,(ShortWitness.actual V k c p x w fits).mpr ⟨valid,?_⟩⟩
    change Accepts V.decider (pair src (fun j=>w (Fin.castLE fits j)))
    rw [whole];exact accept
  · rintro ⟨w,ok⟩
    obtain ⟨valid,accept⟩ := (ShortWitness.actual V k c p x w fits).mp ok
    exact ⟨valid,accepts.mpr ⟨_,accept⟩⟩

end Paper7.CircuitLanguages.Unary
#print axioms Paper7.CircuitLanguages.Unary.short_NP
