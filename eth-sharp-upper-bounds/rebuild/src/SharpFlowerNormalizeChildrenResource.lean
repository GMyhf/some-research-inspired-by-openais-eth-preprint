import SharpFlowerCompactResource
import SharpFlowerNormalizeChildren

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace NormalizeChildren
def leftJob (x : NormalizeChildren) : AnyCompact := ⟨x.n,x.left⟩
def rightJob (x : NormalizeChildren) : AnyCompact := ⟨x.n,x.right⟩

theorem left_exact (x : NormalizeChildren) : x.leftJob.out=records (x.a.acc x.a.rows.length) := by
  have h : x.left≠[] := fun e=>by simpa [e] using x.lp
  simp only [leftJob,AnyCompact.out,AnyCompact.normal,dif_neg h,AnyCompact.atoms,a]
theorem right_exact (x : NormalizeChildren) : x.rightJob.out=records (x.b.acc x.b.rows.length) := by
  have h : x.right≠[] := fun e=>by simpa [e] using x.rp
  simp only [rightJob,AnyCompact.out,AnyCompact.normal,dif_neg h,AnyCompact.atoms,b]
private theorem normal_le (x : AnyCompact) : x.out.length≤x.src.length := by
  change (records x.normal).length≤(records x.raw).length
  rw [records_len,records_len]
  exact Nat.mul_le_mul_right _ x.normal_len_le

theorem exists_poly : Nonempty (PolyRoutine NormalizeChildren input output) := by
  obtain ⟨R⟩:=AnyCompact.exists_poly
  have lp : Prints input (fun x=>x.leftJob.src) := (snd_ _ _).first
  have rp : Prints mid (fun x=>x.rightJob.src) := (snd_ _ _).second
  have lpost : Prints (fun x : NormalizeChildren=>pair x.leftJob.out x.input) mid := by
    let s:=fun x:NormalizeChildren=>pair x.leftJob.out x.input
    have ans : Prints s (fun x=>x.leftJob.out) := fst_ _ _
    have old : Prints s input := snd_ _ _
    apply (old.first.both (ans.both old.second.second)).congr
    intro x
    rw [x.left_exact]
    rfl
  have rpost : Prints (fun x : NormalizeChildren=>pair x.rightJob.out x.mid) output := by
    let s:=fun x:NormalizeChildren=>pair x.rightJob.out x.mid
    have ans : Prints s (fun x=>x.rightJob.out) := fst_ _ _
    have old : Prints s mid := snd_ _ _
    apply ((old.first.both old.second.first).both (old.first.both ans)).congr
    intro x
    rw [x.right_exact]
    rfl
  have lq (x : NormalizeChildren) : x.leftJob.src.length+1≤ResourcePoly.eval (x.input.length+1) .len := by
    simp only [leftJob,AnyCompact.src,input,pair_length,ResourcePoly.eval]
    omega
  have rq (x : NormalizeChildren) : x.rightJob.src.length+1≤ResourcePoly.eval (x.mid.length+1) .len := by
    simp only [rightJob,AnyCompact.src,mid,pair_length,ResourcePoly.eval]
    omega
  obtain ⟨L⟩:=PolyRoutine.of_callback lp lpost (R.reindex leftJob) .len .len lq
    (fun x=>(normal_le x.leftJob).trans ((Nat.le_succ _).trans (lq x)))
  obtain ⟨T⟩:=PolyRoutine.of_callback rp rpost (R.reindex rightJob) .len .len rq
    (fun x=>(normal_le x.rightJob).trans ((Nat.le_succ _).trans (rq x)))
  have g (x : NormalizeChildren) : x.mid.length+1≤ResourcePoly.eval (x.input.length+1) .len := by
    have z:=normal_le x.leftJob
    rw [x.left_exact] at z
    change (records (x.a.acc x.a.rows.length)).length≤(records x.left).length at z
    simp only [mid,input,pair_length,ResourcePoly.eval]
    omega
  exact ⟨PolyRoutine.comp .len g L T⟩

#print axioms exists_poly
end NormalizeChildren
end ETHSharpOuter.SparseDfs.Flower
