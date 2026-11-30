import Paper7.FourCloneMomentPublicDraw

/-! Public finite identifiers for the complete conditional-expectation
scan. Nested product and sum indices use actual arithmetic pairing,
while the graph's vertex and edge numbers come from its input. -/
namespace Paper7.FourCloneMoment.Codes
open CNF Label
variable {V K:Type} [DecidableEq V] (G:Finset (V×V)) {N E X:ℕ}
variable (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
def sum_ {A B:Type} {n m:ℕ} (a:A≃Fin n) (b:B≃Fin m):(A⊕B)≃Fin (n+m):=(a.sumCongr b).trans finSumFinEquiv
def pair {A B:Type} {n m:ℕ} (a:A≃Fin n) (b:B≃Fin m):(A×B)≃Fin (n*m):=(a.prodCongr b).trans finProdFinEquiv
def bool_:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=decide (i=1)
  left_inv b:=by cases b <;>decide
  right_inv i:=by fin_cases i <;>rfl
def literal:Literal G≃Fin (N+(E*2+N*(4*2))):=
  sum_ vertex (sum_ (pair edge bool_) (pair vertex (pair (Equiv.refl _) bool_)))
def column:Column G≃Fin (N*4+(N+(E+N*4))):=
  sum_ (pair vertex (Equiv.refl _)) (sum_ vertex (sum_ edge (pair vertex (Equiv.refl _))))
def wire:Wire G≃Fin ((N+(E*2+N*(4*2)))*2):=pair (literal G vertex edge) bool_
def keys:Key G K≃Fin ((N+(E*2+N*(4*2))+(N*4+(N+(E+N*4))))+(N+X)):=
  sum_ (sum_ (literal G vertex edge) (column G vertex edge)) (sum_ vertex external)
def letters (k:ℕ):Tape k≃Fin (64^k*(64*(63*(64*63)))):=
  pair finFunctionFinEquiv (pair (Equiv.refl _) (pair (Equiv.refl _) (pair (Equiv.refl _) (Equiv.refl _))))
end Paper7.FourCloneMoment.Codes
#print axioms Paper7.FourCloneMoment.Codes.keys
#print axioms Paper7.FourCloneMoment.Codes.letters
