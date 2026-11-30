import Paper7.NormalBarrierMonomialFile
import Paper7.NormalBarrierResidueFiles
import Paper7.NormalBarrierOwnedTemplateFiles

/-! The sparse trial prepares V^(2^i mod p), every auxiliary coordinate,
and both neutral registers from only s,w,p. Modular doubling keeps every
intermediate unary exponent bounded by p. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.WeightFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OwnedTemplateFiles
attribute [local irreducible] Prints Computes

structure Input where
  s : ℕ
  w : ℕ
  p : ℕ
  positive : 0<p
def Input.source (a : Input) : Word:=pair (tally a.s) (pair (tally a.w) (tally a.p))
def Input.ell (a : Input):=Isolation.width a.w a.p
def Input.e (a : Input):=PermissionModulusSchedule.degree a.s
def Input.context_ (a : Input):=pair (tally a.s) (pair (tally 1) (tally a.ell))
def Input.weight (a : Input) (i : Fin a.w):Element a.s 1 a.ell:=
  RootWord.embedding (PermissionModulusLift.lifted a.s) 1 a.ell (generator a.ell^(2^i.val%a.p))

theorem inside (a : Input) (i : Fin a.w) : 2^i.val%a.p<a.ell := by
  have h:=exponent_lt a.positive ({i}:Finset (Fin a.w))
  simpa only [exponent,Finset.sum_singleton] using h

def Input.monomial (a : Input) (i : Fin a.w) : MonomialFile.Input:=⟨a.s,a.ell,2^i.val%a.p,inside a i⟩
def Input.bare (a : Input) : Bare.Problem:=⟨[],a.s,1,a.ell,0,0⟩

theorem decrement {α : Type} {src : α→Word} {n : α→ℕ} (x : Num src n) : Num src (fun a=>n a-1) := by
  apply ((x.both (constant src (tally 1))).then_ (difference _ _)).congr
  intro a;simp only [tally,List.length_replicate]

theorem ell : Num Input.source Input.ell:=
  Capped.totalize (MainUniform.Numbers.plus (MainUniform.Numbers.const Input.source 1)
    (MainUniform.Numbers.mul (copy Input.source).second.first.computes
      (decrement (copy Input.source).second.second).computes))

theorem degree : Num Input.source Input.e :=
  Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const Input.source 4)
    (FieldParameters.logarithm (FieldParameters.maximum (constant Input.source (tally 2)) (copy Input.source).first)).computes)

theorem context_ : Prints Input.source Input.context_:=
  (copy Input.source).first.both ((constant Input.source (tally 1)).both ell)

theorem neutral (b : Bool) : Prints Input.source (fun a=>block a.s 1 a.ell (if b then 1 else 0)) := by
  have prep:Prints Input.source (fun a=>a.bare.source):=(constant _ []).both
    ((copy Input.source).first.both ((constant _ (tally 1)).both
      (ell.both ((constant _ (tally 0)).both (constant _ (tally 0))))))
  exact prep.then_ ((Bare.neutral b).reindex Input.bare)

abbrev AtWeight:=At Input.w
def AtWeight.source:=indexed Input.source Input.w
def AtWeight.power (a : AtWeight):ResidueFiles.Power:=⟨a.1.p,a.1.positive,a.2.val⟩
def AtWeight.monomial (a : AtWeight):=a.1.monomial a.2

theorem AtWeight.printed : Prints AtWeight.source (fun a=>block a.1.s 1 a.1.ell (a.1.weight a.2)) := by
  let src:=AtWeight.source
  have pp:Prints src (ResidueFiles.Power.source ∘ AtWeight.power):=
    (copy src).first.second.second.both (copy src).second
  have pow_:=pp.then_ (ResidueFiles.power.reindex AtWeight.power)
  have de:=((copy src).first.then_ (degree.reindex Sigma.fst))
  have le:=((copy src).first.then_ (ell.reindex Sigma.fst))
  have prep:Prints src (MonomialFile.Input.source ∘ AtWeight.monomial):=de.both (le.both pow_)
  apply (prep.then_ (MonomialFile.printed.reindex AtWeight.monomial)).congr
  intro a
  apply congrArg (block a.1.s 1 a.1.ell)
  exact (MonomialFile.embedding (AtWeight.monomial a)).symm

theorem weights : Prints Input.source (fun a=>table (fun i=>block a.s 1 a.ell (a.weight i))) :=
  collect Input.source Input.w (fun a i=>block a.s 1 a.ell (a.weight i))
    (copy Input.source).second.first AtWeight.printed

end Paper7.NormalBarrier.Isolation.WeightFile
#print axioms Paper7.NormalBarrier.Isolation.WeightFile.weights
#print axioms Paper7.NormalBarrier.Isolation.WeightFile.neutral
