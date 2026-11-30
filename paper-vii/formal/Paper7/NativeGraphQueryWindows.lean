import Paper7.NativeGraphQueryTemplate

/-! Bounds and actual windows for the single original byte file.
The mode area is charged at its real size. Its conservative scratch
bound uses the proved three-edge packing and the active dyadic scale. -/
namespace Paper7.NativeGraphQuery
open NativeGraphProgram NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativePhysicalSlots.Packing NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat
def algebraSize (v:Fin 14→ℕ):ℕ:=(v 5+1)*(v 6+1)*v 4
def exponentSize (v:Fin 14→ℕ) (P:ℕ):ℕ:=P*(2*2^(v 7))*v 8*(v 4).size
def originalBits (R pay tail_:List Bool):List Bool:=R++(pay++tail_)

theorem bounds_ (v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (axis:v 7<v 3) (words_:W (v 3)≤v 0+1) (density:packets (graphTag x y (v 3))≤3*v 0):
    let P:=packets (graphTag x y (v 3));let R:=rawEdges x y Y X;let U:=sum_ (v 0) (v 1) (v 2) (v 3)
    P<U ∧ U≤size_ v ∧ R.length+algebraSize v+exponentSize v P≤size_ v:=by
  let P:=packets (graphTag x y (v 3));let U:=sum_ (v 0) (v 1) (v 2) (v 3)
  have large:3*v 0<U:=by
    have h:=Nat.mul_le_mul_left (v 0) (by omega:2≤v 1+v 2+2)
    unfold U sum_;omega
  have dv:2*2^(v 7)≤v 0+1:=by
    rw [←pow_succ'];exact (Nat.pow_le_pow_right (by decide:0<2) axis).trans ((Nat.pow_le_pow_left (by decide:2≤64) (v 3)).trans words_)
  have wlim:(v 4).size≤v 4:=Nat.size_le.mpr Nat.lt_two_pow_self
  have span:exponentSize v P≤(3*v 0)*(v 0+1)*v 8*v 4:=Nat.mul_le_mul (Nat.mul_le_mul_right (v 8) (Nat.mul_le_mul density dv)) wlim
  have width_: (v 1).size+(v 2).size+2≤v 1+v 2+2:=by
    have a:(v 1).size≤v 1:=Nat.size_le.mpr Nat.lt_two_pow_self
    have b:(v 2).size≤v 2:=Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have r:(rawEdges x y Y X).length≤U:=by
    rw [raw_size];exact (Nat.mul_le_mul_left (v 0) width_).trans (Nat.le_add_left ..)
  change P<U ∧ U≤size_ v ∧ _+_+exponentSize v P≤size_ v
  refine ⟨density.trans_lt large,?_,?_⟩
  · unfold U size_;omega
  · unfold size_ algebraSize;change (rawEdges x y Y X).length≤sum_ (v 0) (v 1) (v 2) (v 3) at r;omega

theorem windows (m:ℤ→Bool) (R S T:List Bool) (N:ℕ) (size:R.length+S.length+T.length≤N)
    (data:∀j:ℕ,j<N→m j=memory (originalBits R S T) j):
    view m 0 R.length=R ∧ view m R.length S.length=S ∧ view m (R.length+S.length) T.length=T:=by
  let xs:=originalBits R S T
  have sz:xs.length=R.length+(S.length+T.length):=by simp only [xs,originalBits,List.length_append]
  have all_:view m 0 xs.length=xs:=(view_congr m (memory xs) 0 xs.length (fun j hj=>data _ (by omega))).trans (memory_view _)
  obtain ⟨one,more⟩:=view_split m 0 R (S++T) all_
  rw [Nat.zero_add] at more;obtain ⟨left,right⟩:=view_split m R.length S T more;exact ⟨one,left,right⟩

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.bounds_
