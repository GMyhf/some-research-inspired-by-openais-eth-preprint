import Paper7.RegionRamWire
import Paper7.RegionRamFrames
/-! Complete standard-file returns determine a unique word even when
the two observations use different stopping clocks and space bounds.
The empty escape is disjoint from every ordinary stack event. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape
open CircuitLanguages.Relativized.RawWriter (sourceCell)

theorem file_inj (x y:Word)
    (cells:∀z b,sourceCell (Fields.word x) z b=sourceCell (Fields.word y) z b):x=y:=by
  have occupied (w:Word) (j:ℕ):sourceCell (Fields.word w) (j:ℤ) 1=decide (j<w.length):=by
    simp only [sourceCell,Fields.word,Int.natCast_nonneg,not_lt_of_ge,Int.toNat_natCast,if_false]
    split <;>simp_all
  have tags (j:ℕ):(j<x.length)↔j<y.length:=by
    have eq:=cells (j:ℤ) 1;rw [occupied,occupied,decide_eq_decide] at eq;exact eq
  have size:x.length=y.length:=by
    apply Nat.le_antisymm (Nat.le_of_not_gt (fun h=>Nat.lt_irrefl _ ((tags y.length).mp h)))
      (Nat.le_of_not_gt (fun h=>Nat.lt_irrefl _ ((tags x.length).mpr h)))
  apply List.ext_getElem size;intro i hi hj
  have eq:=cells (i:ℤ) 0
  simpa only [sourceCell,Fields.word,Int.natCast_nonneg,not_lt_of_ge,if_false,Int.toNat_natCast,
    dif_pos hi,dif_pos hj,Fin.val_zero,if_pos rfl,List.get_eq_getElem] using eq

theorem output_unique {R:Routine} {q x y:Word} {t u W V:ℕ} (l:R.takes q x t W) (r:R.takes q y u V):x=y:=by
  have extends_ {a b:ℕ} (ab:a≤b) (stop:R.device.stopped (run R.device.machine (R.device.initial (Fields.word q)) a)):
      run R.device.machine (R.device.initial (Fields.word q)) b=run R.device.machine (R.device.initial (Fields.word q)) a:=by
    conv_lhs=>rw [←Nat.add_sub_of_le ab,ReductionLanguages.run_add,stopped_padding R.device _ stop]
  have same:run R.device.machine (R.device.initial (Fields.word q)) t=run R.device.machine (R.device.initial (Fields.word q)) u:=
    (le_total t u).elim (fun le=>(extends_ le l.1).symm) (fun le=>extends_ le r.1)
  apply file_inj;intro z b;exact (l.2.2.1 z b).symm.trans ((congrArg (fun a=>a.tape R.out z b) same).trans (r.2.2.1 z b))

theorem event_unique {e f:Event} (eq:e.code=f.code):e=f:=by
  cases e <;>cases f <;> simp [Event.code] at eq ⊢
  all_goals first|exact eq|exact Ram.pair_unique eq

theorem no_escape (e:Event):e.code≠[]:=by cases e <;> simp [Event.code]

def Unambiguous (p:Port):Prop:=∀q a b,p.accepts q a→p.accepts q b→a=b

theorem output_step {p:Port} (one:Unambiguous p) {R:Routine} {q:Word} {a b:Event} {W V t u:ℕ}
    (left:Step p R W q a t) (right:Step p R V q b u):a=b:=by
  rcases left with l|⟨x,j,rfl,l,lx,_,_⟩ <;>rcases right with r|⟨y,k,rfl,r,ry,_,_⟩
  · exact event_unique (output_unique l r)
  · exact False.elim (no_escape _ (output_unique l r))
  · exact False.elim (no_escape _ (output_unique r l))
  · exact congrArg Event.complete (one q x y lx ry)

end Paper7.RegionHierarchy.Deployment.Demand.RamFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamFrames.output_step
