import SharpFlowerBootResource
import SharpFlowerChildCodec

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace ChildCodec
variable {k : ℕ}
private theorem two {s : ChildCodec k→Word}
    (q : Prints s (fun x=>tally x.vars)) : Prints s (fun x=>tally (2*x.vars)) := by
  apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
    (fun _=>q) ((Term.var 0).plus (.var 0))).congr
  intro x
  simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]

/-- Charge real two-child bitmap exports to the visible compact packet
at both stages. Each full bitmap is physically produced before its
buffer is retained; there is no external finite-set access primitive. -/
theorem exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (ChildCodec k) ChildCodec.input ChildCodec.output) := by
  obtain ⟨D⟩:=AnyBitmap.exists_poly k
  have lp : Prints (input (k:=k)) (fun x=>x.a.input) :=
    (two (fst_ _ _).first).both (snd_ _ _).first.second
  have rp : Prints (mid (k:=k)) (fun x=>x.b.input) :=
    (two (fst_ _ _).first).both (snd_ _ _).second.second
  have lpost : Prints (fun x : ChildCodec k=>pair x.a.vector x.input) mid := by
    let s := fun x : ChildCodec k=>pair x.a.vector x.input
    have ans : Prints s (fun x=>x.a.vector) := fst_ _ _
    have old : Prints s input := snd_ _ _
    exact old.first.both ((old.second.first.first.both ans).both old.second.second)
  have rpost : Prints (fun x : ChildCodec k=>pair x.b.vector x.mid) output := by
    let s := fun x : ChildCodec k=>pair x.b.vector x.mid
    have ans : Prints s (fun x=>x.b.vector) := fst_ _ _
    have old : Prints s mid := snd_ _ _
    exact old.first.both (old.second.first.both (old.second.second.first.both ans))
  let size := ResourcePoly.times (.constant 8) .len
  let slots := ResourcePoly.power (ResourcePoly.times (.constant 4) .len) k
  have lq (x : ChildCodec k) : x.a.input.length+1≤size.eval (x.input.length+1) := by
    change x.a.input.length+1≤8*(x.input.length+1)
    simp only [a,AnyBitmap.input,input,header,childFrame,pair_length,
      tally,List.length_replicate]
    omega
  have rq (x : ChildCodec k) : x.b.input.length+1≤size.eval (x.mid.length+1) := by
    change x.b.input.length+1≤8*(x.mid.length+1)
    simp only [b,AnyBitmap.input,mid,header,childFrame,pair_length,
      tally,List.length_replicate]
    omega
  have la (x : ChildCodec k) : x.a.vector.length≤slots.eval (x.input.length+1) := by
    rw [x.a.len]
    change (2*x.vars+1)^k≤(4*(x.input.length+1))^k
    apply Nat.pow_le_pow_left _ k
    simp only [input,header,childFrame,pair_length,tally,List.length_replicate]
    omega
  have ra (x : ChildCodec k) : x.b.vector.length≤slots.eval (x.mid.length+1) := by
    rw [x.b.len]
    change (2*x.vars+1)^k≤(4*(x.mid.length+1))^k
    apply Nat.pow_le_pow_left _ k
    simp only [mid,header,childFrame,pair_length,tally,List.length_replicate]
    omega
  obtain ⟨L⟩:=PolyRoutine.of_callback lp lpost (D.reindex a) size slots lq la
  obtain ⟨R⟩:=PolyRoutine.of_callback rp rpost (D.reindex b) size slots rq ra
  let joint:=ResourcePoly.plus .len (.times (.constant 2) slots)
  have grow (x : ChildCodec k) : x.mid.length+1≤joint.eval (x.input.length+1) := by
    have t := la x
    change x.mid.length+1≤x.input.length+1+2*slots.eval (x.input.length+1)
    simp only [input,childFrame,pair_length] at t
    simp only [mid,input,childFrame,pair_length]
    omega
  exact ⟨PolyRoutine.comp joint grow L R⟩

#print axioms exists_poly
end ChildCodec
end ETHSharpOuter.SparseDfs.Flower
