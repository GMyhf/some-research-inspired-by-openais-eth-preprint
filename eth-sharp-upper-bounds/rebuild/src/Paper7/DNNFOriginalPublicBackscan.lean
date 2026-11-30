import Paper7.DNNFOriginalPublicPointers

/-! The right-child distance is obtained by reading a normalized subtree
in reverse. The pending counter never reaches zero before that subtree
is exhausted. Both counters are real heads on origin-marked tapes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
open WordSimulation.MultiTape

def descent : Layout→ℕ
  | .leaf=>1
  | .one t=>1+1+descent t
  | .two l r=>1+1+descent r+1+descent l

theorem descent_count (t : Layout) : descent t+1=2*t.count := by
  induction t <;> simp only [descent,Layout.count] <;> omega

theorem width_pos (t : Layout) : 0<t.count := by cases t <;> simp [Layout.count]

theorem right_edge (f : ℤ→Letter) (t : Layout) (p k d : ℤ) (ys : List Letter) (kpos : 0≤k)
    (h : Loaded f p (encoded t)) :
    Runs f (state .descend (p+t.count-1) (k+1) d ys) (descent t)
      (state .test (p-1) k (d+t.count) (ys++List.replicate t.count .tick)) := by
  induction t generalizing p k d ys with
  | leaf=>
    have top : f p=.atom:=last f p _ h
    simpa [Layout.count,descent] using scan_atom f p (k+1) d ys top
  | one t ih=>
    let n:ℤ:=t.count
    obtain ⟨body,tr⟩:=parts f p (encoded t) [.unary] h
    have here : f (p+n)=.unary:=by simpa [n,encoded_length,digit] using last f _ _ tr
    have A:=scan_one f (p+n) (k+1) d ys here
    have B:=keep_going f (p+n-1) (k+1) (d+1) (ys++[.tick]) (by omega)
    have C:=ih p k (d+1) (ys++[.tick]) kpos body
    have all:=(A.chain driver B).chain driver C
    have addr : p+((t.count+1:ℕ):ℤ)-1=p+n:=by dsimp [n];omega
    have val : d+1+n=d+((t.count+1:ℕ):ℤ):=by dsimp [n];omega
    simpa only [Layout.count,descent,addr,val,n,List.replicate_succ,List.singleton_append,List.append_assoc] using all
  | two l r hl hr=>
    let L:ℤ:=l.count
    let R:ℤ:=r.count
    obtain ⟨lr,tr⟩:=parts f p (encoded l++encoded r) [.binary] h
    obtain ⟨lh,rh⟩:=parts f p (encoded l) (encoded r) lr
    have right : Loaded f (p+L) (encoded r):=by simpa [L,encoded_length] using rh
    have here : f (p+L+R)=.binary:=by
      simpa [L,R,encoded_length,digit,add_assoc] using last f _ _ tr
    have A:=scan_two f (p+L+R) (k+1) d ys here
    have B:=keep_going f (p+L+R-1) (k+1+1) (d+1) (ys++[.tick]) (by omega)
    have C:=hr (p+L) (k+1) (d+1) (ys++[.tick]) (by omega) right
    have D:=keep_going f (p+L-1) (k+1) (d+1+R) ((ys++[.tick])++List.replicate r.count .tick) (by omega)
    have E:=hl p k (d+1+R) (((ys++[.tick])++List.replicate r.count .tick)) kpos lh
    have all:=((((A.chain driver B).chain driver C).chain driver D).chain driver E)
    have addr : p+((l.count+r.count+1:ℕ):ℤ)-1=p+L+R:=by dsimp [L,R];omega
    have val : d+1+R+L=d+((l.count+r.count+1:ℕ):ℤ):=by dsimp [L,R];omega
    change d+1+R+(l.count:ℤ)=_ at val
    have seq : (((ys++[.tick])++List.replicate r.count .tick)++List.replicate l.count .tick)=ys++List.replicate (l.count+r.count+1) .tick := by
      rw [List.append_assoc,List.append_assoc,List.singleton_append,←List.replicate_add,List.replicate_succ,Nat.add_comm r.count]
    simpa only [Layout.count,descent,addr,seq,val] using all

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.right_edge
