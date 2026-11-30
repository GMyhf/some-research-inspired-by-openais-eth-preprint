import Paper7.AlgebraPermissionRightWhole
import Paper7.AlgebraPermissionFixedHost

/-! A single ordinary output machine recovers the original count
from either actual right-endpoint port. Its source dimensions contain
only size data, and the entire eight-track encoding is charged. -/
namespace Paper7.PermissionRightOriginal
open DefinitionalCNF CNFCloning SourceFormula SourceSeats PermissionUniversalSchedule
  CircuitLanguages Preparation ReductionLanguages
open scoped Classical
noncomputable section
def Reads (f:Input→Input):Prop:=∀(a p k n:ℕ) (z:FinitePrecision.Word p),k<p →
    2*z.valMinAbs.natAbs<2^p → n+1≤PermissionUniversalPostprocess.wordBits a+1 →
    Fields.bits (f (PermissionRightFile.input a p k n z))=BitStream.low (n+1) (PermissionUniversalDecode.read a k p z).toNat []
theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin Q o f (fun x=>C*(x+1)^e) ∧ Reads f:=PermissionRightFile.ordinary

section InputFormula
open PermissionUniversalInstance
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G" => rows F
local notation "α" => offset F+2
local notation "ct" => Fintype.card {x:V→Bool // Holds F x}

theorem value_ (f:Input→Input) (reads:Reads f) (full:Bool) (rank p H dt:ℕ):
    let P:=width F p H dt
    let K:=if full then M F/2-edges F else M F/128-edges F
    let z:=PermissionRightWhole.value G (label F) (assign F) P full rank
    Fields.bits (f (PermissionRightFile.input α P K (Fintype.card V) z))=BitStream.low (Fintype.card V+1) ct []:=by
  let P:=width F p H dt
  let K:=PermissionRightWhole.shift G (k:=offset F) (b:=blocks F) full
  let z:=PermissionRightWhole.value G (label F) (assign F) P full rank
  have mass_:0<M F:=by dsimp [M,mass];positivity
  have l:=mesh (records F) (edges F)
  have high:8*M F<P:=by dsimp [P,width];nlinarith only [mass_,l.1,Nat.mul_le_mul_left (M F) l.1]
  have card:Fintype.card (Clone F)+1≤2^α:=by rw [span];exact (Nat.add_le_add_right (Nat.le_add_right _ (rows F).length) _).trans l.2.1
  have nle:Fintype.card V≤Fintype.card (Clone F):=Fintype.card_le_of_injective (root F) (fun _ _ e=>congrArg Sigma.fst e)
  have fit:Fintype.card V+1≤PermissionUniversalPostprocess.wordBits α+1:=by unfold PermissionUniversalPostprocess.wordBits;omega
  have real:=PermissionRightWhole.reading G (label F) (assign F) P full rank (PermissionUniversalSize.positive_occ F)
    (size F ▸ mass_) (size F ▸ high) card
  have price:K=(if full then M F/2-edges F else M F/128-edges F):=by unfold K PermissionRightWhole.shift;rw [size]
  dsimp only;rw [←price]
  have count:=Fintype.card_congr (solutionEquiv F)
  exact (reads α P K _ z real.1 real.2.1 fit).trans (by rw [real.2.2,Int.toNat_natCast,count])

omit [DecidableEq V] in
theorem fee (full:Bool) (rank p H dt:ℕ):
    let P:=width F p H dt
    let K:=if full then M F/2-edges F else M F/128-edges F
    let z:=PermissionRightWhole.value G (label F) (assign F) P full rank
    (PermissionRightFile.input α P K (Fintype.card V) z).1≤(4*P+Fintype.card V+1)*8:=by
  let P:=width F p H dt
  have mass_:0<M F:=by dsimp [M,mass];positivity
  have l:=mesh (records F) (edges F)
  have high:8*M F<P:=by dsimp [P,width];nlinarith only [mass_,l.1,Nat.mul_le_mul_left (M F) l.1]
  have room:α≤lam F-2:=by have s:=span F;have h:13*a F+4≤lam F:=l.2.2;omega
  have L:2^α≤M F:=(Nat.pow_le_pow_right (by decide) room).trans (by unfold M mass;omega)
  dsimp only;rw [PermissionRightFile.size];split <;> omega
end InputFormula

#print axioms value_
#print axioms fee
end
end Paper7.PermissionRightOriginal
