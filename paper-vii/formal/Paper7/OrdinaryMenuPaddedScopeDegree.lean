import Paper7.OrdinaryMenuPaddedArity
import Paper7.OrdinaryMenuPaddedMainSource

/-! The direct MAIN optimizer's degree hypotheses are proved from the
literal occurrence fibers of the actual padded formula, in its supplied
ordinal order. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions MainUniform MainLayout
open OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def clauseFiber {X:Type} (F:CNF X) (j:Fin F.length):
    {p:Position F//p.1=j}≃Fin F[j].length where
  toFun p:=p.property ▸ p.val.2
  invFun i:=⟨⟨j,i⟩,rfl⟩
  left_inv:=by rintro ⟨⟨a,b⟩,e⟩;cases e;rfl
  right_inv:=fun _=>rfl

variable {X:Type} {k u r:ℕ} (F:CNF X) (sign:Fin k→Bool) (w:Order X)
  (b width:ℕ) (sites:0<(ids F sign).n) (groups:0<r) (positive:0<b+width)
local notation "H" => host F sign
local notation "q" => scope (u:=u) F sign w b width sites groups positive

theorem variable_degree [DecidableEq X] (bounded:∀v,occurrences H v≤b) (j:Fin (q).V):
    Fintype.card {i:Fin (q).I//(q).var i=j}≤b:=by
  let e:{i:Fin (q).I//(q).var i=j}≃CNFCloning.Fiber H ((vars (k:=k) w).name j):=
    (ids F sign).name.subtypeEquiv (fun i=>by
      change (vars (k:=k) w).name.symm (owner H ((ids F sign).name i))=j ↔ _
      constructor
      · intro h
        simpa only [Equiv.apply_symm_apply] using congrArg (vars (k:=k) w).name h
      · intro h
        simpa only [Equiv.symm_apply_apply] using congrArg (vars (k:=k) w).name.symm h)
  rw [Fintype.card_congr e,NormalBarrier.CircuitOrdinary.occurrences_card]
  exact bounded _

theorem factor_degree (bounded:∀c∈H,c.length≤width) (j:Fin (q).F):
    Fintype.card {i:Fin (q).I//(q).fac i=j}≤width:=by
  let e:{i:Fin (q).I//(q).fac i=j}≃{p:Position H//p.1=j}:=
    (ids F sign).name.subtypeEquiv (fun _=>Iff.rfl)
  rw [Fintype.card_congr (e.trans (clauseFiber H j)),Fintype.card_fin]
  exact bounded _ (List.getElem_mem ..)

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.variable_degree
#print axioms Paper7.OrdinaryMenuCore.Padded.factor_degree
