import Paper7.QuantumDoubledPortStream
import Paper7.QuantumMeasuredSelections

/-! Emit the two rows of each open terminal in the original wire
order. The mask and the two-gate history decide which terminals
exist. The actual prefix counter supplies the shared equality ID. -/
noncomputable section
namespace Paper7.QuantumDoubledStream
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubled QuantumEndpointFile QuantumEndpointScan QuantumDoubledNames QuantumRawEdgeRows
open QuantumMeasuredFlags QuantumMeasuredSelections QuantumRawEdgePort NativePhysicalSlots.Stream PermissionExposedCompactRank
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary
def terminal (N G O i j:Term k) (s:Bool):Plan k:=
  let V:=vertices G N
  write_ V O ((Vright V).plus j) (layer s V ((triple G).plus i))
def lookup (N G O B i:Term k) (s:Bool):Plan k:=
  select_ (selectRank B.up N.up i.up index) (terminal N.up G.up O.up i.up index s)
def finals (N G O B:Term k) (s:Bool):Plan k:=
  times N (.guard_ (.read (B.up.plus index)) (lookup N.up G.up O.up B.up index s))
theorem last_word {gs:List (Gate n)} {J:Finset (Fin n)} (N G O I P:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (j:OpenWire gs J) (n_:N.eval v=n) (g_:G.eval v=stages gs) (o_:O.eval v=opens gs J)
    (i_:I.eval v=j.val.val) (p_:P.eval v=rank (flag gs J) j.val.val)
    (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (terminal N G O I P s) v=entry gs x z J (base gs+base gs+offset s (opens gs J)+rank (flag gs J) j.val.val):=by
  let V:=nodes gs;let F:=opens gs J;let a:=rank (flag gs J) j.val.val
  have av:a<F:=(code gs J j).isLt
  have vv:(vertices G N).eval v=V:=by simp only [vertices,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,n_,g_,V,nodes]
  have yy:((triple G).plus I).eval v=3*stages gs+j.val.val:=by simp only [triple,Term.plus,Term.times_value,Term.eval,Bin.eval,g_,i_]
  have xx:((Vright (vertices G N)).plus P).eval v=V+V+a:=by change (vertices G N).eval v+(vertices G N).eval v+P.eval v=_;rw [vv,p_]
  have bound:offset s V+(3*stages gs+j.val.val)<V+V:=by
    have small:=j.val.isLt;cases s <;>simp only [offset,Bool.false_eq_true,↓reduceIte,Nat.zero_add,V,nodes] <;>omega
  rw [terminal,actual_end gs x z J s j,written _ _ _ _ _ _ _ _ (by rw [vv,o_];exact cap)
    (by rw [xx,vv,o_];change V+V+a<V+V+F;omega) (by rw [layer_,vv,yy];exact bound),vv,o_,xx,layer_,vv,yy]
theorem last_rows {gs:List (Gate n)} {J:Finset (Fin n)} {l t:ℕ} (N G O B:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (checked:Checked gs J l t (B.eval v) C m) (n_:N.eval v=n) (g_:G.eval v=stages gs) (o_:O.eval v=opens gs J)
    (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (finals N G O B s) v=finalRows gs J s (entry gs x z J):=by
  have nU:n<U:=by unfold nodes at cap;omega
  rw [finals,repeat_ _ _ _ _ _ _ (by rw [n_];omega),n_,finalRows]
  apply List.flatMap_congr;intro j hj;let i:Fin n:=⟨j,List.mem_range.mp hj⟩;let a:=extend v j
  have data_:Checked gs J l t (B.up.eval a) C m:=by rw [Term.lifted];exact checked
  rw [text_,flag_ B.up index a m C data_ i (index_value ..)]
  by_cases yes:flag gs J j=true
  · simp only [show i.val=j from rfl,if_pos yes]
    have used_:i∈free gs J:=by simpa only [flag,dif_pos i.isLt,decide_eq_true_eq,i] using yes
    let q:OpenWire gs J:=⟨i,used_⟩;let p:=rank (flag gs J) j
    have lim:p<opens gs J:=(code gs J q).isLt
    rw [lookup,selected_ _ _ _ _ _ p _ (by omega) (by
      intro c _;let u:=extend a c
      have data':Checked gs J l t (B.up.up.eval u) C m:=by rw [Term.lifted];exact data_
      have N':N.up.up.eval u=n:=by rw [Term.lifted,Term.lifted,n_]
      have kn:(index : Term (k+1)).up.eval u=j:=by rw [Term.lifted];exact index_value v j
      have cj:index.eval u=c:=index_value a c
      simpa only [cj,kn,p] using rank_ B.up.up N.up.up (index : Term (k+1)).up index u m C data' N' (kn ▸ i.isLt.le))]
    exact last_word N.up.up G.up.up O.up.up (index : Term (k+1)).up index s (extend a p) m U C q
      (by rw [Term.lifted,Term.lifted,n_]) (by rw [Term.lifted,Term.lifted,g_]) (by rw [Term.lifted,Term.lifted,o_])
      (by rw [Term.lifted];exact index_value v j) (index_value ..) cap x z
  · simp only [show i.val=j from rfl,if_neg yes]
#print axioms last_rows
end Paper7.QuantumDoubledStream
end
