import Paper7.WordMultiTapeStreaming

/-! Exact iteration over a run of equal input letters. The second input
head can traverse the run in either direction, with one physical
transition per cell and at most one emitted symbol at that transition. -/
namespace Paper7.WordSimulation.MultiTape.Streaming

def repeatPut (v : Option Z) : ℕ→List Z
  | 0=>[] | n+1=>v.toList++repeatPut v n

theorem repeat_some (z : Z) (n : ℕ) : repeatPut (some z) n=List.replicate n z := by
  induction n with | zero=>rfl | succ n ih=>simp [repeatPut,ih,List.replicate_succ]

theorem repeat_none (n : ℕ) : repeatPut (none : Option Z) n=[] := by induction n <;> simp_all [repeatPut]

theorem sweep (S : Schema Q X Y Z q b) (f : ℤ→X) (g : ℤ→Y)
    (ph : Q) (dir : Fin 3) (emit : Option Z) (token : Y) (x : ℤ)
    (rule : S.transition ph (f x) token=⟨ph,1,dir,emit⟩)
    (n : ℕ) (y : ℤ) (out : List Z) (active : ∀j : Fin n,g (y+(j.val:ℤ)*displacement dir)=token) :
    Runs S f g ⟨ph,x,y,out⟩ n ⟨ph,x,y+(n:ℤ)*displacement dir,out++repeatPut emit n⟩ := by
  induction n generalizing y out with
  | zero=>simp [Runs,MultiTape.run,repeatPut]
  | succ n ih=>
    let d:=displacement dir
    have hit : g y=token:=by simpa using active ⟨0,by omega⟩
    have first : Runs S f g ⟨ph,x,y,out⟩ 1 ⟨ph,x,y+d,out++emit.toList⟩ := by
      simpa only [next,hit,rule,d,show displacement 1=0 from rfl,add_zero] using single S f g ⟨ph,x,y,out⟩
    have more (j : Fin n) : g (y+d+(j.val:ℤ)*displacement dir)=token := by
      convert active j.succ using 2;dsimp [d];ring
    have all:=first.chain S (ih (y+d) (out++emit.toList) more)
    have eq : y+d+(n:ℤ)*displacement dir=y+((n+1:ℕ):ℤ)*displacement dir := by dsimp [d];ring
    simpa only [Nat.one_add,eq,List.append_assoc,repeatPut] using all

end Paper7.WordSimulation.MultiTape.Streaming
#print axioms Paper7.WordSimulation.MultiTape.Streaming.sweep
