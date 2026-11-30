import Paper7.MainUniformMinimum
import Paper7.MainUniformLabelUpdate

/-! Greedy label choices made on the actual integer collision scores.
A fresh key has an available word at or below its previous average,
and the computed least-index minimizer attains at least this decrease. -/
noncomputable section
namespace Paper7.MainUniform.Labels.Table
open NativeDfsControl NativeDfsControl.Files Numbers MainConditional MainAverage
open scoped BigOperators

abbrev Assignment (c:Table):=State (Fin c.keys) (Fin c.words)
def fee (c:Table) (p:c.Assignment) (key:Fin c.keys) (word:Fin c.words):ℕ:=
  c.score (Function.update p key (some word))
def pick (c:Table) (p:c.Assignment) (key:Fin c.keys):Fin c.words:=Minimum.chosen c.positive (fee c p key)
def next (c:Table) (p:c.Assignment) (key:Fin c.keys):c.Assignment:=
  Function.update p key (some (pick c p key))
def history (c:Table):ℕ→c.Assignment
  | 0=>fun _=>none
  | j+1=>if h:j<c.keys then next c (history c j) ⟨j,h⟩ else history c j

theorem next_cost (c:Table) (p:c.Assignment) (i:Fin c.keys) (fresh:p i=none):
    MainConditional.cost c.term (c.next p i)≤MainConditional.cost c.term p:=by
  letI:Nonempty (Fin c.words):=⟨⟨0,c.positive⟩⟩
  let g:=fun v:Fin c.words=>MainConditional.cost c.term (Function.update p i (some v))
  obtain ⟨v,h⟩:=exists_le_mean g
  have m:=Minimum.best c.positive (fee c p i) v
  have less:=((c.score_le _ _).mp m)
  change MainConditional.cost c.term (c.next p i)≤g v at less
  exact less.trans (h.trans_eq (cost_step c.term p i fresh))

theorem preserved (c:Table) (j:ℕ) (v:Fin c.keys):
    (j≤v.val→c.history j v=none) ∧ (v.val<j→(c.history j v).isSome):=by
  induction j with
  | zero=>exact ⟨fun _=>rfl,fun h=>by omega⟩
  | succ j ih=>
    by_cases h:j<c.keys
    · let index:Fin c.keys:=⟨j,h⟩
      rw [history,dif_pos h]
      by_cases eq:v=index
      · subst v
        exact ⟨fun h=>by change j+1≤j at h;omega,fun _=>by simp [next,index]⟩
      · have saved:c.next (c.history j) index v=c.history j v:=Function.update_of_ne eq _ _
        rw [show c.next (c.history j) ⟨j,h⟩ v=c.history j v from saved]
        have ne:v.val≠j:=fun bad=>eq (Fin.ext bad)
        exact ⟨fun hh=>ih.1 (by omega),fun hh=>ih.2 (by omega)⟩
    · rw [history,dif_neg h]
      have:=v.isLt
      exact ⟨fun hh=>ih.1 (by omega),fun _=>ih.2 (by omega)⟩

theorem price (c:Table) (j:ℕ):MainConditional.cost c.term (c.history j)≤MainConditional.cost c.term (fun _=>none):=by
  induction j with
  | zero=>exact le_rfl
  | succ j ih=>
    by_cases h:j<c.keys
    · rw [history,dif_pos h]
      exact (next_cost c (c.history j) ⟨j,h⟩ ((preserved c j ⟨j,h⟩).1 le_rfl)).trans ih
    · rwa [history,dif_neg h]

def labels (c:Table) (i:Fin c.keys):Fin c.words:=(c.history c.keys i).getD ⟨0,c.positive⟩
theorem final_state (c:Table) (i:Fin c.keys):c.history c.keys i=some (c.labels i):=by
  have live:=(preserved c c.keys i).2 i.isLt
  unfold labels
  cases eq_:(history c c.keys i) with
  | none=>simp only [eq_,Option.isSome_none,Bool.false_eq_true] at live
  | some a=>rfl

theorem balanced (c:Table):
    (∑e,(c.term e).eval (fun k=>c.labels k.val))≤MainAverage.mean (fun p:Fin c.keys→Fin c.words=>∑e,(c.term e).eval (fun k=>p k.val)):=by
  letI:Inhabited (Fin c.words):=⟨⟨0,c.positive⟩⟩
  have h:=price c c.keys
  rw [show c.history c.keys=(fun j=>some (c.labels j)) from funext (final_state c)] at h
  simpa only [MainConditional.cost,MainConditional.Term.complete,MainConditional.Term.initial,mean_sum] using h

end Paper7.MainUniform.Labels.Table
#print axioms Paper7.MainUniform.Labels.Table.balanced
