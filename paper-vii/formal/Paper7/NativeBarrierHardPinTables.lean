import Paper7.NativeBarrierHardPinTerminal

namespace Paper7.NativeHardPins
namespace Tables
def words:ℕ→List (List Bool)
  | 0=>[[]]
  | n+1=>(words n).map (false::·)++(words n).map (true::·)
theorem rows_count (n:ℕ):(words n).length=2^n:=by induction n with|zero=>rfl|succ n ih=>simp [words,ih,pow_succ];omega
theorem word_mem (bits:List Bool):bits∈words bits.length:=by
  induction bits with
  | nil=>simp [words]
  | cons b t ih=>cases b <;>simp [words,ih]

inductive Kind where
  | equality
  | clause (signs:List Bool)
def sameBits:List Bool→Bool
  | []=>true
  | a::t=>t.all (·==a)
def Kind.test : Kind→List Bool→Bool
  | .equality,bs=>sameBits bs
  | .clause signs,bs=>(bs.zip signs).any fun p=>p.1==p.2
structure Record (E:Type) where
  ports:List E
  kind:Kind
def Record.rows (r:Record E):List (List Bool×Bool):=(words r.ports.length).map fun b=>(b,r.kind.test b)
def Record.lookup (r:Record E) (x:E→Bool):Bool:=
  let bs:=r.ports.map x
  r.rows.any fun t=>(t.1==bs)&&t.2
theorem looked (r:Record E) (x:E→Bool):r.lookup x=r.kind.test (r.ports.map x):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Record.lookup,Record.rows,List.any_eq_true,List.mem_map,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨w,_,rfl⟩,eq,h⟩;change w=r.ports.map x at eq;change r.kind.test w=true at h;simpa only [eq] using h
  · intro h;let bs:=r.ports.map x
    exact ⟨(bs,r.kind.test bs),⟨bs,by simpa [bs] using word_mem bs,rfl⟩,rfl,h⟩

theorem equal_test (L:List E) (s:E→Bool):
    sameBits (L.map s)=true ↔ ∀a∈L,∀b∈L,s a=s b:=by
  cases L with
  | nil=>simp [sameBits]
  | cons c t=>
    simp only [List.map_cons,sameBits,List.all_map,List.all_eq_true,Function.comp_apply,beq_iff_eq]
    constructor
    · intro h a ha b hb
      have all (e:E) (he:e∈c::t):s e=s c:=by rcases List.mem_cons.mp he with rfl|mem;exact rfl;exact h e mem
      exact (all a ha).trans (all b hb).symm
    · intro h e he;exact h e (List.mem_cons_of_mem _ he) c List.mem_cons_self

def localList : (d:ℕ)→(q:Fin (Comb.nodes d))→List {e:Comb.Edge d // Comb.attached d q e}
  | 0,q=>q.elim0
  | 1,q=>[⟨.inl 0,by change (0:Fin 1)=q;exact Subsingleton.elim ..⟩]
  | 2,q=>[⟨.inl 0,by change (0:Fin 1)=q;exact Subsingleton.elim ..⟩,
           ⟨.inl 1,by change (0:Fin 1)=q;exact Subsingleton.elim ..⟩]
  | k+3,q=>[⟨Comb.left q,Comb.left_attached q⟩,⟨Comb.center q,Comb.middle_at q⟩,⟨Comb.right q,Comb.right_attached q⟩]
theorem local_mem (d:ℕ) (q:Fin (Comb.nodes d)) (e:{e:Comb.Edge d // Comb.attached d q e}):
    e∈localList d q:=by
  match d with
  | 0=>exact q.elim0
  | 1=>rcases e with ⟨i,h⟩;cases i with|inl i=>have hi:i=0:=Subsingleton.elim ..;subst i;simp [localList]|inr j=>exact j.elim0
  | 2=>rcases e with ⟨i,h⟩;cases i with
       | inl i=>fin_cases i <;>simp [localList]
       | inr j=>exact j.elim0
  | k+3=>
    obtain ⟨e,h⟩:=e;rcases (Comb.three q e).mp h with rfl|rfl|rfl <;>simp [localList]
theorem local_size (d:ℕ) (q:Fin (Comb.nodes d)):(localList d q).length≤3:=by
  match d with|0=>exact q.elim0|1|2|k+3=>simp [localList]

variable {V:Type} {F:DefinitionalCNF.CNF V}
def copy (P:Sparse.Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))):Record (Sparse.Port P (.inl ⟨v,q⟩)):=
  ⟨(localList _ q).map fun e=>Sparse.localPort P v q e.val e.property,.equality⟩
def clause (P:Sparse.Ports F) (c:Fin F.length):Record (Sparse.Port P (.inr c)):=
  ⟨List.ofFn fun i:Fin (F[c].length)=>Sparse.clausePort P c ⟨⟨c,i⟩,rfl⟩,.clause (F[c].map Prod.snd)⟩
def subdivide (e:E):Record (E×Bool):=⟨[(e,false),(e,true)],.equality⟩

theorem copied (P:Sparse.Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))) (s:Sparse.Port P (.inl ⟨v,q⟩)→Bool):
    (copy P v q).lookup s=true ↔ Sparse.equal P v q s:=by
  rw [looked];simp only [copy,Kind.test,equal_test,List.mem_map]
  constructor
  · intro all a ha b hb
    exact all _ ⟨⟨a,ha⟩,local_mem _ q _,rfl⟩ _ ⟨⟨b,hb⟩,local_mem _ q _,rfl⟩
  · rintro all _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩;exact all a.val a.property b.val b.property

theorem subdivision_value (e:E) (s:E×Bool→Bool):
    (subdivide e).lookup s=decide (s (e,false)=s (e,true)):=by
  rw [looked];cases a:s (e,false) <;>cases b:s (e,true) <;>simp [subdivide,Kind.test,sameBits,a,b]

end Tables
end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.Tables.looked
#print axioms Paper7.NativeHardPins.Tables.copied

