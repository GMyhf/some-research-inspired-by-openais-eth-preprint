import Paper7.MainUniformScopeDesign

/-! The label file selected by the integer comparison program satisfies
the two simultaneous original MAIN width bounds. Empty factor scopes
are reset to the designated default label by the source repair rule. -/
noncomputable section
namespace Paper7.MainUniform.Scope.Source
open MainLayout MainConditional MainAverage Labels
open scoped BigOperators

def scenario (c:Source):(Fin (c.V+c.F)→Fin c.words)≃Scenarios (Fin c.Q) (Fin c.r) (Fin c.V) (Fin c.F):=
  c.wordMap.trans keyMap
def ordinaryEnergy (c:Source):Scenarios (Fin c.Q) (Fin c.r) (Fin c.V) (Fin c.F)→ℚ:=
  objective c.var c.fac c.b c.w
def rawCost (c:Source) (a:Fin (c.V+c.F)→Fin c.words):ℚ:=∑e,(c.db.term e).eval (fun k=>a k.val)
def off (c:Source):ℚ:=offset (Fin c.Q) (Fin c.r) (Fin c.V) (Fin c.I) c.b c.w

theorem total (c:Source) (a:Fin (c.V+c.F)→Fin c.words):
    c.rawCost a=c.scale*(c.ordinaryEnergy (c.scenario a)+c.off):=by
  have terms_:c.ordinaryEnergy (c.scenario a)=(∑e,c.weight a e)-c.off:=
    objective_tests c.var c.fac c.b c.w (c.wordMap a)
  rw [terms_,sub_add_cancel,Finset.mul_sum]
  calc
    _=∑e:c.Test,(c.db.term (c.codes e)).eval (fun k=>a k.val):=(c.codes.sum_comp (fun e:Fin c.vis=>(c.db.term e).eval (fun k=>a k.val))).symm
    _=_:=Finset.sum_congr rfl (fun e _=>price c a e)

theorem mean_scale {J:Type} [Fintype J] (a:ℚ) (f:J→ℚ):mean (fun z=>a*f z)=a*mean f:=by
  rw [mean,←Finset.mul_sum,mean,mul_div_assoc]

def chosen (c:Source):Scenarios (Fin c.Q) (Fin c.r) (Fin c.V) (Fin c.F):=c.scenario c.db.labels

theorem efficient (c:Source):c.ordinaryEnergy c.chosen≤mean c.ordinaryEnergy:=by
  letI:Nonempty (Fin c.words):=⟨⟨0,Nat.pow_pos c.groups⟩⟩
  have h:c.rawCost c.db.labels≤mean c.rawCost:=c.db.balanced
  rw [show c.rawCost=(fun a=>c.scale*(c.ordinaryEnergy (c.scenario a)+c.off)) from funext (total c)] at h
  rw [mean_scale,mean_add,mean_const,mean_equiv] at h
  exact le_of_add_le_add_right ((mul_le_mul_iff_right₀ c.scale_pos).mp h)

theorem bounds (c:Source)
    (hv:∀v,Fintype.card {i:Fin c.I // c.var i=v}≤c.b)
    (hf:∀f,Fintype.card {i:Fin c.I // c.fac i=f}≤c.w)
    (bins:2*(c.b+c.w)*(Fintype.card (Label (Fin c.Q) (Fin c.r)))^2≤c.I)
    (groups_:2*c.Q*c.r^2≤c.V):
    (∀f,(∀i,c.fac i≠f)→∀t,repair c.fac c.chosen.2 f t=default) ∧
    (∀u,Fintype.card (Label (Fin c.Q) (Fin c.r))*multiplicity c.var c.fac c.chosen.1 (repair c.fac c.chosen.2) u≤2*c.I) ∧
    (∀t g,c.r*Fintype.card {x:Fin c.V // c.chosen.1 x t=g}≤2*c.V):=by
  simpa only [Fintype.card_fin] using selected_bounds c.var c.fac c.b c.w c.degree_ hv hf
    (by simpa only [Fintype.card_fin] using bins) (by simpa only [Fintype.card_fin] using groups_)
    c.chosen (efficient c)

end Paper7.MainUniform.Scope.Source
#print axioms Paper7.MainUniform.Scope.Source.total
#print axioms Paper7.MainUniform.Scope.Source.bounds
