import Paper7.WilliamsIKWGlobalList
import Paper7.MainUniformSparseLogic

/-! A fixed ordinary multi-tape file operation multiplies a variable number
of residues. Each intermediate accumulator is reduced modulo the supplied Q. -/
noncomputable section
namespace Paper7.WilliamsIKW.Residues
open MainUniform MainUniform.Numbers MainUniform.Labels MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files
open scoped BigOperators
def pref (Q:ℕ) (v:Fin n→ℕ) (j:ℕ):ℕ:=(∏i∈Finset.univ.filter (fun a:Fin n=>a.val<j),v i)%Q
theorem start_ (Q:ℕ) (v:Fin n→ℕ) (q:1<Q):pref Q v 0=1:=by simp [pref,Nat.mod_eq_of_lt q]
theorem end_ (Q:ℕ) (v:Fin n→ℕ):pref Q v n=(∏i:Fin n,v i)%Q:=by simp [pref]
theorem next_ (Q:ℕ) (v:Fin n→ℕ) (j:Fin n):pref Q v (j.val+1)=(pref Q v j.val*v j)%Q:=by
  classical
  have add_:Finset.univ.filter (fun i:Fin n=>i.val<j.val+1)=insert j (Finset.univ.filter (fun i:Fin n=>i.val<j.val)):=by
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff];omega
  unfold pref;rw [add_,Finset.prod_insert (by simp),Nat.mod_mul_mod,Nat.mul_comm]
theorem product {α:Type} {src:α→Files.Word} (n Q:α→ℕ) (v:(x:α)→Fin (n x)→ℕ)
    (has:∀x,0<n x) (big:∀x,1<Q x) (len:N src n) (modulus:N src Q)
    (items:N (key src (n:=n)) (fun z=>v z.1 z.2)):
    N src (fun x=>(∏i:Fin (n x),v x i)%Q x):=by
  let ctx:=fun x=>Files.pair (src x) (Files.pair (tally (n x)) (tally (Q x)))
  let frame:=fun (x:α) (j:ℕ)=>Files.pair (ctx x) (Files.pair (tally j) (tally (pref (Q x) (v x) j)))
  let at_:=fun z:Item n=>frame z.1 z.2.val
  have read:Computes at_ at_:=(copy at_).computes
  have c:Computes at_ (ctx∘Sigma.fst):=read.first
  have i:N at_ (fun z=>z.2.val):=read.second.first
  have u:N at_ (fun z=>v z.1 z.2):=(c.first.both i).then_ items
  have mod_:N at_ (Q∘Sigma.fst):=c.second.second
  have j:=plus i (const at_ 1)
  have step:N at_ (fun z=>pref (Q z.1) (v z.1) (z.2.val+1)):=
    (rem_ (mul read.second.second u) mod_ (fun z=>(big z.1).le)).congr (fun z=>congrArg tally (next_ _ _ z.2).symm)
  have move:Computes at_ (fun z=>decide (z.2.val+1=n z.1)::frame z.1 (z.2.val+1)):=by
    apply ((equals j c.second.first).append (c.both (j.both step))).congr;intro z;rfl
  have init:Prints ctx (fun x=>frame x 0):=by
    apply ((copy ctx).both ((constant ctx []).both (constant ctx [true]))).congr
    intro x;unfold frame;rw [start_ _ _ (big x)];rfl
  have final_:Prints (fun x=>frame x (n x)) (fun x=>tally ((∏i:Fin (n x),v x i)%Q x)):=by
    apply (copy (fun x=>frame x (n x))).second.second.congr
    intro x;exact congrArg tally (end_ ..)
  have size_ (x:α):(ctx x).length=2*(src x).length+2*n x+Q x+2:=by
    simp only [ctx,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  have body:=Loops.bounded ctx _ n frame has 8 1 (fun x j h=>by
    have acc:=Nat.mod_lt (∏i∈Finset.univ.filter (fun a:Fin (n x)=>a.val<j),v x i) (show 0<Q x from (big x).le)
    change pref (Q x) (v x) j<Q x at acc
    simp only [frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one,size_];omega)
    1 1 (fun x=>by rw [size_];simp only [pow_one,one_mul];omega) init final_ move
  exact ((copy src).computes.both (len.both modulus)).then_ body
end Paper7.WilliamsIKW.Residues
#print axioms Paper7.WilliamsIKW.Residues.product
