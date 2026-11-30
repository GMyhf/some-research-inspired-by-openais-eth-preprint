import Paper7.DNNFOriginalPublicBackscan

/-! Complete the public reverse scan, return to the original binary node,
and print its delimiter. The source position and both unary counters are
restored for the next record. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
open WordSimulation.MultiTape

theorem homing (f : ℤ→Letter) (p : ℤ) (n : ℕ) (ys : List Letter) :
    Runs f (state .home p 0 n ys) n (state .home (p+n) 0 0 ys) := by
  induction n generalizing p with
  | zero=>simp [Runs,Cursors.Runs,run]
  | succ n ih=>
    have eq : command .home (f p) (origin 0) (origin (n+1))=⟨.home,2,1,0,none⟩:=by
      have ne : (n:ℤ)+1≠0:=by omega
      simp [origin,command,ne]
    have one : Runs f (state .home p 0 (n+1) ys) 1 (state .home (p+1) 0 n ys) := by
      simpa [displacement] using step_rule f _ _ _ _ _ _ eq
    have more:=one.chain driver (ih (p+1))
    have pos : p+1+n=p+((n+1:ℕ):ℤ):=by omega
    simpa only [Nat.one_add,pos,Nat.cast_add,Nat.cast_one] using more

theorem plain (f : ℤ→Letter) (p : ℤ) (a : Letter) (ys : List Letter) (source : f p=a) (simple : a≠.binary) :
    Runs f (state .main p 0 0 ys) 1 (state .main (p+1) 0 0 (ys++[a])) := by
  have eq : command .main (f p) (origin 0) (origin 0)=⟨.main,2,1,1,some a⟩ := by rw [source];cases a <;> simp_all [command]
  simpa [displacement] using step_rule f _ _ _ _ _ _ eq

theorem branch (f : ℤ→Letter) (t : Layout) (p : ℤ) (ys : List Letter)
    (h : Loaded f p (encoded t)) (top : f (p+t.count)=.binary) :
    Runs f (state .main (p+t.count) 0 0 ys) (3*t.count+3)
      (state .main (p+t.count+1) 0 0 ((ys++List.replicate (t.count+1) .tick)++[.binary])) := by
  let u:ℤ:=t.count
  let digits:=(ys++[.tick])++List.replicate t.count Letter.tick
  have eqA : command .main (f (p+u)) (origin 0) (origin 0)=⟨.descend,0,2,2,some .tick⟩:=by rw [top];rfl
  have A : Runs f (state .main (p+u) 0 0 ys) 1 (state .descend (p+u-1) 1 1 (ys++[.tick])) := by
    simpa [displacement] using step_rule f _ _ _ _ _ _ eqA
  have B : Runs f (state .descend (p+u-1) 1 1 (ys++[.tick])) (descent t) (state .test (p-1) 0 (1+u) digits):=by
    simpa only [u,digits,zero_add,add_zero,Nat.cast_one] using right_edge f t p 0 1 (ys++[.tick]) (by decide) h
  have eqC : command .test (f (p-1)) (origin 0) (origin (1+u))=⟨.home,1,1,1,none⟩:=rfl
  have C : Runs f (state .test (p-1) 0 (1+u) digits) 1 (state .home (p-1) 0 (1+u) digits):=by
    simpa [displacement] using step_rule f _ _ _ _ _ _ eqC
  have uv : ((t.count+1:ℕ):ℤ)=1+u:=by dsimp [u];omega
  have here : p-1+(1+u)=p+u:=by omega
  have D : Runs f (state .home (p-1) 0 (1+u) digits) (t.count+1) (state .home (p+u) 0 0 digits):=by
    simpa only [uv,here] using homing f (p-1) (t.count+1) digits
  have eqE : command .home (f (p+u)) (origin 0) (origin 0)=⟨.main,2,1,1,some .binary⟩:=rfl
  have E : Runs f (state .home (p+u) 0 0 digits) 1 (state .main (p+u+1) 0 0 (digits++[.binary])):=by
    simpa [displacement] using step_rule f _ _ _ _ _ _ eqE
  have Z:=((((A.chain driver B).chain driver C).chain driver D).chain driver E)
  have tt : 1+descent t+1+(t.count+1)+1=3*t.count+3:=by have :=descent_count t;omega
  have out : digits=ys++List.replicate (t.count+1) .tick:=by simp [digits,List.replicate_succ]
  simpa only [tt,out,u] using Z

def program : Layout→List Letter
  | .leaf=>[.atom]
  | .one t=>program t++[.unary]
  | .two l r=>(program l++program r)++(List.replicate (r.count+1) .tick++[.binary])

def work : Layout→ℕ
  | .leaf=>1
  | .one t=>work t+1
  | .two l r=>work l+work r+(3*r.count+3)

theorem all_records (f : ℤ→Letter) (t : Layout) (p : ℤ) (out : List Letter) (h : Loaded f p (encoded t)) :
    Runs f (state .main p 0 0 out) (work t) (state .main (p+t.count) 0 0 (out++program t)) := by
  induction t generalizing p out with
  | leaf=>exact plain f p .atom out (last f p _ h) (by decide)
  | one t ih=>
    obtain ⟨body,tail⟩:=parts f p (encoded t) [.unary] h
    have top : f (p+t.count)=.unary:=by simpa [encoded_length,digit] using last f _ _ tail
    have rest:=plain f _ .unary (out++program t) top (by decide)
    have pos : p+t.count+1=p+((t.count+1:ℕ):ℤ):=by omega
    simpa only [work,program,Layout.count,pos,List.append_assoc] using (ih p out body).chain driver rest
  | two l r hl hr=>
    obtain ⟨body,tail⟩:=parts f p (encoded l++encoded r) [.binary] h
    obtain ⟨a,b⟩:=parts f p (encoded l) (encoded r) body
    have rfile : Loaded f (p+l.count) (encoded r):=by simpa [encoded_length] using b
    have top : f (p+l.count+r.count)=.binary:=by simpa [encoded_length,digit,add_assoc] using last f _ _ tail
    have first:=hl p out a
    have second:=hr (p+l.count) (out++program l) rfile
    have third:=branch f r (p+l.count) ((out++program l)++program r) rfile top
    have pos : p+l.count+r.count+1=p+((l.count+r.count+1:ℕ):ℤ):=by omega
    simpa only [work,program,Layout.count,pos,List.append_assoc] using (first.chain driver second).chain driver third

theorem cost (t : Layout) : work t≤t.count*(3*t.count+3) := by
  induction t with
  | leaf=>decide
  | one t ih=>
    change work t+1≤(t.count+1)*(3*(t.count+1)+3)
    apply (Nat.add_le_add_right ih 1).trans
    rw [Nat.succ_mul t.count]
    gcongr <;> omega
  | two l r hl hr=>
    let n:=l.count+r.count+1
    have a : work l≤l.count*(3*n+3):=hl.trans (by gcongr;dsimp [n];omega)
    have b : work r≤r.count*(3*n+3):=hr.trans (by gcongr;dsimp [n];omega)
    have c : 3*r.count+3≤3*n+3:=by dsimp [n];omega
    change work l+work r+(3*r.count+3)≤(l.count+r.count+1)*(3*n+3)
    rw [Nat.succ_mul (l.count+r.count),Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add a b) c

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.all_records
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.cost
