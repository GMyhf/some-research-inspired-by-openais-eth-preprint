import Paper7.DegreeThreeXorSignals

/-! The four always-used directed crossbars of the original figure 7,
in the top-to-bottom order of figure 8. Doubling each crossbar leaves
one chosen parallel arc per row. The five drawn exclusive-or links
then force all four arc choices and the opposite boundary value. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross
def rung:Fin 4→Fin 14:=![13,9,8,4]
def fromVertex:Fin 4→Fin 8:=![7,4,3,0]
def toVertex:Fin 4→Fin 8:=![6,5,2,1]
theorem injective_rung:Function.Injective rung:=by decide
theorem rung_endpoints {V E:Type} (G:Graph V E) (a b:E) (i:Fin 4):
    XorGraph.source G a b (rung i)=.inr (fromVertex i) ∧ XorGraph.target G a b (rung i)=.inr (toVertex i):=by
  fin_cases i <;>exact ⟨rfl,rfl⟩
theorem compulsory {V E:Type} [Fintype V] [DecidableEq V] (G:Graph V E) (a b:E) (ne:a≠b)
    (t:(XorGraph.graph G a b).Tour) (i:Fin 4):t.Uses (.inr (rung i)):=by
  obtain ⟨⟨mode,p,h⟩,rfl⟩:=XorGraph.build_surjective G a b ne t
  cases mode <;>fin_cases i <;>rfl

def links (top bottom:Bool) (up:Fin 4→Bool):Prop:=top≠up 0 ∧ (!up 0)≠up 1 ∧
  (!up 1)≠up 2 ∧ (!up 2)≠up 3 ∧ (!up 3)≠bottom
private theorem five:∀x y a b c d:Bool,(x≠a ∧ (!a)≠b ∧ (!b)≠c ∧ (!c)≠d ∧ (!d)≠y) ↔
    y=(!x) ∧ a=(!x) ∧ b=(!x) ∧ c=(!x) ∧ d=(!x):=by
  intro x y a b c d;cases x <;>cases y <;>cases a <;>cases b <;>cases c <;>cases d <;>decide
theorem four_links (top bottom:Bool) (up:Fin 4→Bool):
    links top bottom up↔bottom=(!top) ∧ up=(fun _=> !top):=by
  unfold links;rw [five]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨a,b,c,d⟩;funext i;fin_cases i <;>assumption
  · rintro eq;exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2,congrFun eq 3⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.compulsory
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.four_links
