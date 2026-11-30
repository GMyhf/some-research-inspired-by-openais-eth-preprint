import Paper7.MainUniformLeafWork

/-! The original per-leaf bit and gate exponent for the single machine
which reads the signed formula and prints the complete circuit. -/
noncomputable section
namespace Paper7.MainUniform.ScheduledLeaf
open MarkedIncidence NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files Numbers Labels
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter MainSparse
open scoped BigOperators Topology
namespace Formula
def extent (p:Formula):ℕ:=p.V+p.F+p.m
theorem name_bound {m:ℕ} (v:Option (Fin m)):(entry v).length≤m+3:=by
  simp only [entry,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_nil,tally,List.length_replicate]
  cases v with
  | none=>change 2*1+0+1≤_;omega
  | some i=>change 2*1+i.val+1≤_;have h:=i.isLt;omega

theorem size:Small extent (fun p=>p.file.length):=by
  have dim (j:Fin 4):Small extent (fun p=>p.dims j):=by
    apply ((Small.const extent 3).mul (Small.same extent)).of_le;intro p
    have h:=p.sites
    fin_cases j
    · change p.V≤3*(p.V+p.F+p.m);omega
    · change p.F≤3*(p.V+p.F+p.m);omega
    · change p.I≤3*(p.V+p.F+p.m);omega
    · change p.m≤3*(p.V+p.F+p.m);omega
  have vars:Small extent (fun p=>p.V):=dim 0
  have factors:Small extent (fun p=>p.F):=dim 1
  have sites_:Small extent (fun p=>p.I):=dim 2
  have prim:Small extent (fun p=>p.m):=dim 3
  have coordinates_:Small extent (fun p=>p.coordinates.length):=by
    unfold coordinates;apply Small.pair
    · simp only [bank_size];exact sites_.mul vars
    · simp only [bank_size];exact sites_.mul factors
  have records (p:Formula) (l:List Word) (ok:∀x∈l,x.length≤3*(p.m+3)+1):
      (Records.serial l).length≤l.length*(2*(3*(p.m+3)+1)+1):=by
    induction l with
    | nil=>simp [Records.serial]
    | cons v rest ih=>
      have this:=ok v List.mem_cons_self
      have tail:=ih (fun x h=>ok x (List.mem_cons_of_mem _ h))
      simp only [Records.cons,NativeDfsLeaf.Product.pair_size,List.length_cons,Nat.add_mul,Nat.one_mul];omega
  have rs:Small extent (fun p=>(Records.serial (List.ofFn p.record)).length):=by
    apply (vars.mul (((Small.const extent 2).mul ((((Small.const extent 3).mul (prim.add (Small.const _ 3))).add (Small.const _ 1)))).add (Small.const _ 1))).of_le
    intro p
    have lim (x) (hx:x∈List.ofFn p.record):x.length≤3*(p.m+3)+1:=by
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      rw [record,NativeDfsLeaf.Product.pair_size]
      have h:=name_bound (p.pin i false);have g:=name_bound (p.pin i true);omega
    simpa only [List.length_ofFn] using records p _ lim
  have signs:Small extent (fun p=>(List.ofFn p.sign).length):=by simpa only [List.length_ofFn] using sites_
  exact (Small.tuple dim).pair (coordinates_.pair (signs.pair rs))
end Formula

def costRate (n:ℕ):ℝ:=(n:ℝ)*(Nat.clog 2 (Nat.clog 2 n):ℝ)^2/Real.sqrt (Nat.clog 2 n)
theorem liftRate (a d:ℕ) :∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:Large,p.V=n→
    (a*(p.scale+1)^d:ℕ)≤(K:ℝ)*(p.extent+1:ℕ)^e*Real.exp (C*costRate n):=by
  obtain ⟨B,b,bytes⟩:=Formula.size
  let g:ℕ→ℕ:=fun s=>B*(s+1)^b+2*s^2+1
  have poly:PolyBound (fun t=>a*(g t)^d):=by
    dsimp only [g];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,small⟩:=poly
  refine ⟨K,e,d*20000,?_⟩
  filter_upwards [work_eventually] with n work_
  intro p eq_
  let T:=Real.exp (20000*costRate n)
  have nn:n≤p.extent:=by rw [←eq_];unfold Formula.extent;omega
  have ip:p.source.length≤B*(p.extent+1)^b:=bytes p.toFormula
  have positive:1≤T:=Real.one_le_exp (by dsimp [costRate];positivity)
  have work':(work p.V:ℝ)≤((2*p.extent^2:ℕ):ℝ)*T:=by
    rw [eq_];apply work_.trans
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · gcongr
    · apply Real.exp_le_exp.mpr;dsimp only [costRate];ring_nf;exact le_rfl
  have pay:((p.scale+1:ℕ):ℝ)≤(g p.extent:ℝ)*T:=by
    have file:(p.source.length:ℝ)≤((B*(p.extent+1)^b:ℕ):ℝ)*T:=
      (by exact_mod_cast ip: (p.source.length:ℝ)≤((B*(p.extent+1)^b:ℕ):ℝ)).trans (le_mul_of_one_le_right (by positivity) positive)
    unfold Large.scale g;simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [file,work',positive]
  have power:=pow_le_pow_left₀ (by positivity) pay d
  have coeff:((a*(g p.extent)^d:ℕ):ℝ)≤(K:ℝ)*(p.extent+1:ℕ)^e:=by exact_mod_cast small p.extent
  calc
    ((a*(p.scale+1)^d:ℕ):ℝ)≤(a:ℝ)*((g p.extent:ℝ)*T)^d:=by push_cast at power ⊢;exact mul_le_mul_of_nonneg_left power (by positivity)
    _=((a*(g p.extent)^d:ℕ):ℝ)*Real.exp ((d*20000:ℕ)*costRate n):=by
      rw [mul_pow,←mul_assoc];push_cast;rw [show T^d=Real.exp ((d:ℝ)*(20000*costRate n)) by exact (Real.exp_nat_mul ..).symm];ring_nf
    _≤_:=mul_le_mul_of_nonneg_right coeff (Real.exp_pos _).le

theorem raw_original:∃D:Decider,∃o:Fin D.k,∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:Formula,p.V=n→
    ∃g:Large,g.toFormula=p ∧
    let budget:ℝ:=(K:ℝ)*(p.extent+1:ℕ)^e*Real.exp (C*costRate n)
    ∃t W:ℕ,FileCall.Returns D o (Fields.word p.file) (Fields.word g.leaf.output) t W ∧
      (t:ℝ)≤budget ∧ (W:ℝ)≤budget ∧ (g.leaf.program.length:ℝ)≤budget ∧ g.leaf.Sound:=by
  obtain ⟨D,o,A,i,run⟩:=Large.compiler
  obtain ⟨B,j,written⟩:=WorkTape.size Large.compiler (fun _=>Nat.le_add_right ..)
  have poly:PolyBound (fun z=>A*(z+1)^i+B*(z+1)^j):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨a,d,price⟩:=poly
  obtain ⟨K,e,C,bound⟩:=liftRate a d
  refine ⟨D,o,K,e,C,?_⟩;filter_upwards [eventual,bound] with n ready cost
  intro p eq_;let g:Large:=⟨p,eq_ ▸ ready⟩
  obtain ⟨t,ht,ret⟩:=run g
  have total:=price g.scale
  have move:A*(g.scale+1)^i≤a*(g.scale+1)^d:=(Nat.le_add_right ..).trans total
  have gates:g.leaf.program.length≤a*(g.scale+1)^d:=g.leaf.gate_bound.trans ((written g).trans ((Nat.le_add_left ..).trans total))
  let W:=A*(g.scale+1)^i
  have hs:=cost g eq_
  refine ⟨g,rfl,t,W,ret,?_,?_,?_,g.leaf.sound_ g.degree_room⟩
  · exact (by exact_mod_cast ht.trans move : (t:ℝ)≤(a*(g.scale+1)^d:ℕ)).trans hs
  · exact (by exact_mod_cast move : (W:ℝ)≤(a*(g.scale+1)^d:ℕ)).trans hs
  · exact (by exact_mod_cast gates : (g.leaf.program.length:ℝ)≤(a*(g.scale+1)^d:ℕ)).trans hs
end Paper7.MainUniform.ScheduledLeaf
#print axioms Paper7.MainUniform.ScheduledLeaf.raw_original
