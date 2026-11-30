import Paper7.AlgebraPairRounding
import Paper7.AlgebraWordFactors

/-! The two independently chosen physical copy indices are extended to a
single positive representative on every original arc. The Boolean tags
record path direction only; the physical layout words are read separately. -/

namespace Paper7.SixPorts
open Equiv Finset Function PairRounding BlockSpread DrawLaw TourSampling WordRestriction SixSwitch
open scoped Classical BigOperators
variable {N k K:ℕ} [Nonempty (Fin K)] {Q:Type}
variable (fit:6*k≤N) (σ:Perm (Fin N)) (u:Fin k→PairRounding.Option (Fin K))

def arcs (i:Fin k):Arrow (Fin N)×Arrow (Fin N):=split (project (actual fit i) σ)
def endpoint (a:Fin k×Bool):CopyCuts.Edge N:=(CopyCuts.arrows N).symm (if a.2 then (arcs fit σ a.1).2 else (arcs fit σ a.1).1)
def copyAt (a:Fin k×Bool):Fin K:=if a.2 then (u a.1).1.2 else (u a.1).1.1

theorem position (b:Fin k) (v:Bool):
    (endpoint fit σ (b,v)).val=(SixSwitch.v (ring fit σ) b (tail v).castSucc,SixSwitch.v (ring fit σ) b (head v)):=by
  cases v <;> rfl

theorem unique:Injective (endpoint fit σ):=by
  rintro ⟨b,v⟩ ⟨c,w⟩ h
  have loc:=(position fit σ b v).symm.trans ((congrArg Subtype.val h).trans (position fit σ c w))
  have e:=(ring fit σ).port.injective (congrArg Prod.fst loc)
  exact Prod.ext (congrArg (fun p:Fin k×Fin 6=>p.1) e)
    ((by decide:Injective (fun b:Bool=>(tail b).castSucc)) (congrArg (fun p:Fin k×Fin 6=>p.2) e))

noncomputable def rep:CopyCuts.Edge N→Fin K:=Function.extend (endpoint fit σ) (copyAt u) (fun _=>Classical.arbitrary (Fin K))

theorem chosen (a:Fin k×Bool):rep fit σ u (endpoint fit σ a)=copyAt u a:=(unique fit σ).extend_apply ..

noncomputable def source:WordRestriction.Source N k K 0 Bool where
  fit:=fit
  labels:=σ
  representative:=rep fit σ u
  live:=⟨endpoint fit σ,unique fit σ⟩
  location:=position fit σ
  words:=fun b _=>b
  separated:=fun _=>Bool.false_ne_true

theorem pin_at (a:Fin k×Bool):pin (source fit σ u) a=(endpoint fit σ a,copyAt u a):=by
  change (endpoint fit σ a,rep fit σ u (endpoint fit σ a))=_;rw [chosen]

def physical:PairBias.Live N (Fin K)≃CopyCuts.Port N K:=(CopyCuts.arrows N).symm.prodCongr (Equiv.refl _)

theorem signed_actual (c:Q→CopyCuts.Port N K→Bool) (q:Q):
    (∑b,PairRounding.signed (fun p=>c q (physical p)) (arcs fit σ b) (u b))=
      BangCore.dot (AnalysisSplit.vec (fun q b=>c q (pin (source fit σ u) (b,false)))
        (fun q b=>c q (pin (source fit σ u) (b,true))) q) (BangCore.bitSign ∘ fun b=>(u b).2):=by
  unfold BangCore.dot;apply sum_congr rfl;intro b _
  simp only [AnalysisSplit.vec,Function.comp_apply,pin_at fit σ u]
  change BangCore.bitSign (u b).2*(_-_) = (_-_)*BangCore.bitSign (u b).2
  exact mul_comm ..

#print axioms position
#print axioms unique
#print axioms chosen
#print axioms signed_actual
end Paper7.SixPorts
