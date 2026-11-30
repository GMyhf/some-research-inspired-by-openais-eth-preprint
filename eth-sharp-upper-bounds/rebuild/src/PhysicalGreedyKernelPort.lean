import PhysicalGreedyStep

namespace ETHSharpOuter.PhysicalGreedy
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

def Live.query (s : Live) : Word := pair s.bank.candidate s.body

/-- The compact kernel does not need the selector's exclusive bound; strip
that length-delimited field before calling it. The rank remains intact. -/
theorem strip_limit : Prints (fun s : Live => s.bank.request) Live.query := by
  let x := fun s : Live => mask s.rankWidth s.rank
  let y := fun s : Live => pair (mask s.rankWidth s.bound) s.body
  have rank : Prints (fun s : Live => s.bank.request) x := fst_ x y
  have ctx : Prints (fun s : Live => s.bank.request) y := snd_ x y
  exact rank.both ctx.second

theorem accepts_kernel (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ (s : Live) (t W : ℕ),
      FileCall.Returns D d (Fields.word s.query) (Fields.word s.response) t W →
      let P := C*(s.bank.request.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o
        (Fields.word s.bank.request) (Fields.word s.response) u (max P W) := by
  obtain ⟨A,a,C,e,ready⟩ := strip_limit.returns
  refine ⟨call A a D,slot a d,C,e,?_⟩
  intro s t W last
  obtain ⟨p,hp,first⟩ := ready s
  obtain ⟨u,hu,run_⟩ := FileCall.executed A a D d _ _ _ p t p W first last
  refine ⟨u,by omega,space_mono run_ (max_le_max_right _ hp)⟩

#print axioms strip_limit
#print axioms accepts_kernel
end ETHSharpOuter.PhysicalGreedy
