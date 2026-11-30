import Paper7.RegionDemandLeaf
/-! Per-region bounds on the actual descending dependency lists. The largest
price always belongs to a single real path prefix and its end height. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl.Files

def predecessors (x:Source) (v:ℕ):List ℕ:=(x.region v).successors.filter (fun w=>decide (w<v))

def Within (x:Source):ℕ→ℕ→Prop
  | 0,v=>(x.region v).successors=[]
  | n+1,v=>∀k:Key x.limit,x.legal v k→Within x n k.vertex

def Query.child (q:Query) (k:Key q.x.limit) (edge:q.x.legal q.v k):Query:=
  ⟨⟨q.x,k.vertex,edge.2.1.trans q.live⟩,k.ports,edge.2.2⟩

def largest (g:ℕ→ℝ):List ℕ→ℝ
  | []=>0
  | v::xs=>max (g v) (largest g xs)

theorem price_mem (g:ℕ→ℝ) {v:ℕ} (xs:List ℕ) (hv:v∈xs):g v≤largest g xs:=by
  induction xs with
  | nil=>simp at hv
  | cons w xs ih=>
    rcases List.mem_cons.mp hv with eq|inside
    · subst v;exact le_max_left ..
    · exact (ih inside).trans (le_max_right ..)

theorem largest_mono {g f:ℕ→ℝ} (le:∀v,g v≤f v) (xs:List ℕ):largest g xs≤largest f xs:=by
  induction xs with
  | nil=>rfl
  | cons w xs ih=>exact max_le_max (le w) ih

theorem attained (g:ℕ→ℝ) (xs:List ℕ) (good:0<largest g xs):∃v∈xs,largest g xs=g v:=by
  induction xs with
  | nil=>exact (lt_irrefl 0 good).elim
  | cons w xs ih=>
    by_cases dom:largest g xs≤g w
    · exact ⟨w,List.mem_cons_self ..,max_eq_left dom⟩
    · have eq:largest g (w::xs)=largest g xs:=max_eq_right (le_of_not_ge dom)
      obtain ⟨v,hv,x⟩:=ih (eq ▸ good);exact ⟨v,List.mem_cons_of_mem _ hv,eq.trans x⟩

def multiplier (x:Source) (C:ℝ) (v:ℕ):ℝ:=(2:ℝ)^(C*(x.region v).cost)
def price (x:Source) (h:ℕ→ℕ) (C:ℝ):ℕ→ℕ→ℝ
  | 0,v=>(2:ℝ)^(h v)*multiplier x C v
  | n+1,v=>max ((2:ℝ)^(h v)) (largest (price x h C n) (predecessors x v))*multiplier x C v

theorem multi_one (x:Source) {C:ℝ} (hc:0≤C) (v:ℕ):1≤multiplier x C v:=Real.one_le_rpow (by norm_num) (mul_nonneg hc (CircuitBlocks.fee_nonneg ..))

theorem price_mono (x:Source) (h:ℕ→ℕ) {C K:ℝ} (le:C≤K) (n v:ℕ):price x h C n v≤price x h K n v:=by
  have mul_ (v:ℕ):multiplier x C v≤multiplier x K v:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right le (CircuitBlocks.fee_nonneg ..))
  have non (v:ℕ):0≤multiplier x C v:=Real.rpow_nonneg (by norm_num) _
  induction n generalizing v with
  | zero=>exact mul_le_mul_of_nonneg_left (mul_ v) (by positivity)
  | succ n ih=>
    apply mul_le_mul (max_le_max_left _ (largest_mono ih _)) (mul_ v) (non v)
    exact (pow_nonneg (by norm_num:0≤(2:ℝ)) _).trans (le_max_left ..)

inductive Path (x:Source):ℕ→ℕ→List ℕ→Prop where
  | stop (v:ℕ):Path x v v [v]
  | next {v w e xs}:w∈(x.region v).successors→w<v→Path x w e xs→Path x v e (v::xs)

theorem realized (x:Source) (h:ℕ→ℕ) (C:ℝ) (n v:ℕ):∃e xs,Path x v e xs ∧ xs.length≤n+1 ∧
    price x h C n v=(2:ℝ)^((h e:ℝ)+C*(xs.map (fun w=>(x.region w).cost)).sum):=by
  have singleton (v:ℕ):(2:ℝ)^(h v)*multiplier x C v=(2:ℝ)^((h v:ℝ)+C*(([v].map (fun w=>(x.region w).cost)).sum)):=by
    rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_natCast];simp [multiplier]
  induction n generalizing v with
  | zero=>exact ⟨v,[v],.stop _,by simp,singleton v⟩
  | succ n ih=>
    let best:=largest (price x h C n) (predecessors x v)
    by_cases head_:best≤(2:ℝ)^(h v)
    · refine ⟨v,[v],.stop _,by simp,?_⟩
      change max _ best*_= _;rw [max_eq_left head_];exact singleton v
    · have more:(2:ℝ)^(h v)<best:=lt_of_not_ge head_
      obtain ⟨w,hit,top⟩:=attained (price x h C n) (predecessors x v) ((pow_pos (by norm_num:0<(2:ℝ)) _).trans more)
      obtain ⟨e,xs,path,size,eq⟩:=ih w
      obtain ⟨member,drop⟩:=List.mem_filter.mp hit
      refine ⟨e,v::xs,.next member (of_decide_eq_true drop) path,by simpa only [List.length_cons] using Nat.succ_le_succ size,?_⟩
      change max _ best*_= _;rw [max_eq_right more.le,show best=price x h C n w from top,eq]
      unfold multiplier;rw [←Real.rpow_add (by norm_num:0<(2:ℝ))];congr 1
      simp only [List.map_cons,List.sum_cons];ring

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.realized
