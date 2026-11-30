import Paper7.QuantumFairMass

/-! Conditional sampling follows only the returned prefix. Its proof
uses the implicit marginal tree, one actual zero-extension numerator
per visited node, and a fresh fair-bit string at each output position. -/
noncomputable section
namespace Paper7.QuantumSampler
open QuantumSurd QuantumDyadic Filter Topology
def add (x y:Pair):Pair:=⟨x.a+y.a,x.b+y.b⟩
theorem add_value (x y:Pair):value (add x y)=value x+value y:=by simp [value,add];ring
inductive Tree : ℕ→Type
  | leaf (x:Pair):Tree 0
  | split (left right:Tree n):Tree (n+1)
def Bits:ℕ→Type | 0=>Unit | n+1=>Bool×Bits n
def Tapes:ℕ→Type | 0=>Unit | n+1=>List Bool×Tapes n
def total:{n:ℕ}→Tree n→Pair
  | _,.leaf x=>x | _,.split A B=>add (total A) (total B)
def weight:{n:ℕ}→Tree n→Bits n→Pair
  | _,.leaf a,_=>a | _,.split A B,(b,s)=>if b then weight B s else weight A s
def Nonnegative:{n:ℕ}→Tree n→Prop
  | _,.leaf x=>0≤value x | _,.split A B=>Nonnegative A ∧ Nonnegative B
theorem root_nonneg (F:Tree n) (h:Nonnegative F):0≤value (total F):=by
  induction F with | leaf=>exact h | split A B ih jh=>exact (add_value _ _).ge.trans' (add_nonneg (ih h.1) (jh h.2))
theorem bounds (F:Tree n) (h:Nonnegative F) (y:Bits n):0≤value (weight F y) ∧ value (weight F y)≤value (total F):=by
  induction F with
  | leaf x=>exact ⟨h,le_rfl⟩
  | split A B ih jh=>
    rcases y with ⟨b,z⟩;have p:=root_nonneg A h.1;have q:=root_nonneg B h.2
    cases b
    · obtain ⟨a,s⟩:=ih h.1 z;exact ⟨a,s.trans ((le_add_of_nonneg_right q).trans_eq (add_value _ _).symm)⟩
    · obtain ⟨a,s⟩:=jh h.2 z;exact ⟨a,s.trans ((le_add_of_nonneg_left p).trans_eq (add_value _ _).symm)⟩
def sample:{n:ℕ}→Tree n→Tapes n→Option (Bits n)
  | _,.leaf _,_=>some ()
  | _,.split A B,(w,ws)=>match walk (add (total A) (total B)) (total A) 0 0 w with
    | .zero=>(sample A ws).map (fun z=>(false,z))
    | .one=>(sample B ws).map (fun z=>(true,z))
    | .more=>none
def massAt (t:ℕ):{n:ℕ}→Tree n→Bits n→ℝ
  | _,.leaf _,_=>1
  | _,.split A B,(false,y)=>share (add (total A) (total B)) (total A) t .zero*massAt t A y
  | _,.split A B,(true,y)=>share (add (total A) (total B)) (total A) t .one*massAt t B y
theorem distribution (F:Tree n) (h:Nonnegative F) (positive:0<value (total F)) (y:Bits n):
    Tendsto (fun t=>massAt t F y) atTop (𝓝 (value (weight F y)/value (total F))):=by
  induction F with
  | leaf a=>change 0<value a at positive;change Tendsto (fun _:ℕ=>(1:ℝ)) _ (𝓝 (value a/value a));rw [div_self positive.ne'];exact tendsto_const_nhds
  | split A B ih jh=>
    let P:=add (total A) (total B);let a:=value (total A);let b:=value (total B)
    have S:value P=a+b:=add_value ..;have p:0<value P:=positive
    have an:0≤a:=root_nonneg A h.1;have bn:0≤b:=root_nonneg B h.2
    have le_:a≤value P:=by linarith
    rcases y with ⟨v,y⟩;cases v
    · change Tendsto (fun t=>share P (total A) t .zero*massAt t A y) _ (𝓝 (value (weight A y)/value P))
      by_cases pos:0<a
      · have q:= (zero_limit P (total A) p an le_).mul (ih h.1 pos y)
        convert q using 2;change _=a/value P*(value (weight A y)/a);field_simp
      · have az:a=0:=by linarith
        have z:value (weight A y)=0:=le_antisymm ((bounds A h.1 y).2.trans_eq az) (bounds A h.1 y).1
        simp [explicit_zero P (total A) p az,z]
    · change Tendsto (fun t=>share P (total A) t .one*massAt t B y) _ (𝓝 (value (weight B y)/value P))
      by_cases pos:0<b
      · have q:=(one_limit P (total A) p an le_).mul (jh h.2 pos y)
        convert q using 2;change _=(1-a/value P)*(value (weight B y)/b);field_simp;rw [S];ring
      · have bz:b=0:=by linarith
        have az:value (total A)=value P:=by change a=_;linarith
        have z:value (weight B y)=0:=le_antisymm ((bounds B h.2 y).2.trans_eq bz) (bounds B h.2 y).1
        simp [explicit_one P (total A) p az,z]
#print axioms distribution
end Paper7.QuantumSampler
end
