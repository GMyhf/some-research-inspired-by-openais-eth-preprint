import Paper7.MainUniformWordFold
import Paper7.RegionDeploymentSources
import Paper7.FinitePrecisionPhysicalChart

/-! An ordinary machine for multiplying a run-time sequence of affine
linear polynomials over the signed word ring. It keeps one rectangular
bank of the requested low coefficients and updates it at each factor. -/
noncomputable section
namespace Paper7.MainUniform.Taylor
open NativeDfsControl NativeDfsControl.Files Numbers Polynomial
open scoped Polynomial BigOperators

structure Product where
  w : ℕ
  n : ℕ
  J : ℕ
  bits : 0<w
  factors : 0<n
  orders : 0<J
  a : Fin n→ℤ
  b : Fin n→ℤ
namespace Product
def dims (p:Product):Fin 3→ℕ:=![p.w,p.n,p.J]
def arr (p:Product) (f:Fin p.n→ℤ):Word:=Words.bank p.w p.n (Words.expansion f)
def file (p:Product):Word:=pair (tuple p.dims) (pair (p.arr p.a) (p.arr p.b))
def affine (p:Product) (j:ℕ):ℤ[X]:=C (Words.expansion p.a j)+C (Words.expansion p.b j)*X
def partial_ (p:Product):ℕ→ℤ[X]
  | 0=>1
  | j+1=>p.partial_ j*p.affine j
def value (p:Product) (j:ℕ) (i:Fin p.J):ℤ:=(p.partial_ j).coeff i.val
def front (p:Product) (j:ℕ):Word:=Words.bank p.w p.J (Words.expansion (p.value j))
def ready (p:Product):Word:=pair p.file (p.front 0)
def state (p:Product) (j:ℕ):Word:=pair p.file (pair (tally j) (p.front j))

theorem partial_eq (p:Product) (j:ℕ):p.partial_ j=∏h∈Finset.range j,p.affine h:=by
  induction j with
  | zero=>simp [partial_]
  | succ j ih=>rw [partial_,ih,Finset.prod_range_succ]
theorem finite (p:Product):p.partial_ p.n=∏h:Fin p.n,(C (p.a h)+C (p.b h)*X):=by
  rw [partial_eq,←Fin.prod_univ_eq_prod_range];simp only [affine,Words.expanded]
def prev {j:ℕ} (i:Fin j):Fin j:=⟨i.val-1,by have:=i.isLt;omega⟩
theorem succ_value (p:Product) (h:Fin p.n) (i:Fin p.J):p.value (h.val+1) i=
    p.value h.val i*p.a h+(if i.val=0 then 0 else p.value h.val (prev i))*p.b h:=by
  simp only [value,partial_,affine,Words.expanded,mul_add,←mul_assoc,coeff_add,coeff_mul_C]
  cases hi:i.val with
  | zero=>simp
  | succ m=>simp [hi,coeff_mul_X,prev]

theorem ix (i:Fin 3):N file (fun p=>p.dims i):=(copy file).computes.first.then_ (tuple_field dims i).computes
theorem charge (p:Product) (i:Fin 3):p.dims i≤p.file.length:=by
  have h:=RegionHierarchy.Deployment.tuple_charge p.dims i
  rw [file,NativeDfsLeaf.Product.pair_size];omega

theorem seed:Computes file (fun p=>p.front 0):=by
  let row:=fun z:Σp:Product,Fin p.J=>pair z.1.file (tally z.2.val)
  have ix_:N row (fun z=>z.2.val):=(copy row).computes.second
  have w:N row (fun z=>z.1.w):=(copy row).computes.first.then_ ((ix 0).reindex Sigma.fst)
  have z:=Words.nat_word row (fun i=>i.1.w) (fun _=>0) (fun _=>Nat.two_pow_pos _) w (const row 0)
  have one:=Words.nat_word row (fun i=>i.1.w) (fun _=>1) (fun i=>
    lt_of_lt_of_le (by decide:1<2^1) (Nat.pow_le_pow_right (by decide:0<2) i.1.bits)) w (const row 1)
  apply Words.write file Product.w Product.J (fun p=>p.value 0) orders (ix 2)
  apply (Loops.choose (equals ix_ (const row 0)) one z).congr;intro i
  dsimp only;simp only [decide_eq_true_eq,value,partial_,coeff_one]
  by_cases e:i.2.val=0 <;>simp [e]

abbrev Live:=Σp:Product,Fin p.n
def src (z:Live):Word:=z.1.state z.2.val
def width (z:Live):ℕ:=z.1.w
def count (z:Live):ℕ:=z.1.J
def poly (z:Live):Fin (count z)→ℤ:=z.1.value z.2.val
def A (z:Live):ℤ:=z.1.a z.2
def B (z:Live):ℤ:=z.1.b z.2
theorem raw:Computes src (fun z=>z.1.file):=(copy src).computes.first
theorem w_file:N src width:=raw.then_ ((ix 0).reindex Sigma.fst)
theorem J_file:N src count:=raw.then_ ((ix 2).reindex Sigma.fst)
theorem j_file:N src (fun z=>z.2.val):=(copy src).computes.second.first
theorem v_file:Computes src (fun z=>z.1.front z.2.val):=(copy src).computes.second.second
theorem a_file:Words.Out src width A:=Words.read src width (fun z=>z.1.n) (fun z=>z.1.a) Sigma.snd w_file j_file raw.second.first
theorem b_file:Words.Out src width B:=Words.read src width (fun z=>z.1.n) (fun z=>z.1.b) Sigma.snd w_file j_file raw.second.second

abbrev Row:=Σz:Live,Fin (count z)
def row (r:Row):Word:=pair (src r.1) (tally r.2.val)
theorem old:Computes row (src∘Sigma.fst):=(copy row).computes.first
theorem index:N row (fun r=>r.2.val):=(copy row).computes.second
theorem rowwidth:N row (width∘Sigma.fst):=old.then_ (w_file.reindex Sigma.fst)
theorem read_at (i:(r:Row)→Fin (count r.1)) (at_:N row (fun r=>(i r).val)):Words.Out row (width∘Sigma.fst) (fun r=>poly r.1 (i r)):=
  Words.read row (width∘Sigma.fst) (count∘Sigma.fst) (fun r=>poly r.1) i rowwidth at_ (old.then_ (v_file.reindex Sigma.fst))

theorem entry:Words.Out row (width∘Sigma.fst) (fun r=>r.1.1.value (r.1.2.val+1) r.2):=by
  have v:=read_at Sigma.snd index
  have p:=read_at (fun r=>prev r.2) (minus index (const row 1))
  have zero:=Words.nat_word row (width∘Sigma.fst) (fun _=>0) (fun _=>Nat.two_pow_pos _) rowwidth (const row 0)
  have earlier:Words.Out row (width∘Sigma.fst) (fun r=>if r.2.val=0 then 0 else poly r.1 (prev r.2)):=by
    apply (Loops.choose (equals index (const row 0)) zero p).congr;intro r
    dsimp only;simp only [decide_eq_true_eq];split_ifs <;>rfl
  have a:=Words.arithmetic row (width∘Sigma.fst) _ _ .mul v (old.then_ (a_file.reindex Sigma.fst))
  have b:=Words.arithmetic row (width∘Sigma.fst) _ _ .mul earlier (old.then_ (b_file.reindex Sigma.fst))
  apply (Words.arithmetic row (width∘Sigma.fst) _ _ .add a b).congr
  intro r;dsimp only [Words.operation,A,B,poly];rw [succ_value]

theorem next:Computes src (fun z=>z.1.front (z.2.val+1)):=
  Words.write src width count _ (fun z=>z.1.orders) J_file entry

theorem step:Computes src (fun z=>decide (z.2.val+1=z.1.n)::z.1.state (z.2.val+1)):=by
  have inc:=plus j_file (const src 1)
  apply ((equals inc (raw.then_ ((ix 1).reindex Sigma.fst))).append (raw.both (inc.both next))).congr
  intro z;rfl

theorem compiled:Computes file (fun p=>p.front p.n):=by
  have sz (p:Product) (j:ℕ) (h:j≤p.n):(p.state j).length≤4*(p.ready.length+1)^1:=by
    have n:p.n≤p.file.length:=charge p 1
    simp only [state,ready,front,NativeDfsLeaf.Product.pair_size,Words.size,tally,List.length_replicate,pow_one];omega
  have rounds (p:Product):p.n≤1*(p.ready.length+1)^1:=by
    have n:p.n≤p.file.length:=charge p 1
    simp only [ready,NativeDfsLeaf.Product.pair_size,Nat.one_mul,pow_one];omega
  have start:Prints ready (fun p=>p.state 0):=(copy ready).first.both ((constant _ []).both (copy ready).second)
  have loop:=Loops.bounded ready _ Product.n state factors 4 1 sz 1 1 rounds start (copy _).second.second step
  exact ((copy file).computes.both seed).then_ loop

end Product
end Paper7.MainUniform.Taylor
#print axioms Paper7.MainUniform.Taylor.Product.succ_value
#print axioms Paper7.MainUniform.Taylor.Product.compiled
