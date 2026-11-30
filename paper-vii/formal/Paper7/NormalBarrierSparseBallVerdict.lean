import Paper7.NormalBarrierSparseBallPhysical
import Paper7.NormalBarrierBallBoundedFile

namespace Paper7.NormalBarrier.SparsePhysical
open LowWeight LowWeight.Physical CircuitEncoding CircuitLanguages ReductionLanguages
open CapacityPatternsFinite (volume)

def entries (C:Circuit (Fin w)) (D:Finset (Fin w)):=C.eval (indicator Dᶜ)
def promise (C:Circuit (Fin w)) (t:ℕ):=sparseClass t (entries C)
def radius (w t:ℕ):=min w (Nat.log 2 t)

theorem original_point (C:Circuit (Fin w)) (D:Finset (Fin w)):value C (asList D)=entries C D:=by
  change C.eval (inputs w (zeros (asList D)))=C.eval (indicator Dᶜ)
  congr 1;funext i;change bit (zeros (asList D)) i.val=indicator Dᶜ i
  rw [bit_zeros _ _ (by simp [asList]),indicator_at]
  simp [indicator]

theorem complete_ (C:Circuit (Fin w)) (t:ℕ) (bound:promise C t):ball C (radius w t)=true ↔ ∃x:Fin w→Bool,C.eval x=true:=by
  constructor
  · intro z;obtain ⟨xs,_,hit⟩:=List.any_eq_true.mp z;exact ⟨_,hit⟩
  · rintro ⟨x,yes⟩
    let D:=Finset.univ.filter (fun i=>x i=false)
    have truth:indicator Dᶜ=x:=by funext i;simp [D,indicator]
    have accept:entries C D=true:=by rw [entries,truth];exact yes
    obtain ⟨X,small,seen⟩:=(test_ball_complete t bound).mp ⟨D,accept⟩
    have hd:X.card≤radius w t:=by simpa only [CapacityPatternsFinite.mem_informationSet,Fintype.card_fin,radius] using small
    exact List.any_eq_true.mpr ⟨asList X,(listed w _ _).mpr ⟨List.length_ofFn,(cardinal X).trans_le hd⟩,(original_point C X).trans seen⟩

theorem radius_input:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (d:ℕ),d≤w →
    let W:=K*(Raw.cost C+1)^e
    ∃s,s≤volume w d*W ∧ NativeDfsControl.FileCall.Returns M o (Fields.word (Raw.bare C d)) (Fields.word [ball C d]) s W:=
  Scan.radius_file job ball visits_

end Paper7.NormalBarrier.SparsePhysical
#print axioms Paper7.NormalBarrier.SparsePhysical.complete_
#print axioms Paper7.NormalBarrier.SparsePhysical.radius_input

