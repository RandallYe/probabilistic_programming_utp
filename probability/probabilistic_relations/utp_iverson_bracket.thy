section \<open> Iverson Bracket \<close>

theory utp_iverson_bracket
  imports "UTP2.utp"
          "infsum_laws"
begin 

unbundle UTP_Syntax
print_bundles

(* Switch off lattice syntax from UTP *)
bundle no_UTP_lattice_syntax
begin

no_notation
  Orderings.bot ("\<top>") and
  Orderings.top ("\<bottom>") and
  inf  (infixl "\<squnion>" 70) and
  sup  (infixl "\<sqinter>" 65) and
  Inf  ("\<Squnion> _" [900] 900) and
  Sup  ("\<Sqinter> _" [900] 900)

no_syntax
  "_INF1"     :: "pttrns \<Rightarrow> 'b \<Rightarrow> 'b"           ("(3\<Squnion>_./ _)" [0, 10] 10)
  "_INF"      :: "pttrn \<Rightarrow> 'a set \<Rightarrow> 'b \<Rightarrow> 'b"  ("(3\<Squnion>_\<in>_./ _)" [0, 0, 10] 10)
  "_SUP1"     :: "pttrns \<Rightarrow> 'b \<Rightarrow> 'b"           ("(3\<Sqinter>_./ _)" [0, 10] 10)
  "_SUP"      :: "pttrn \<Rightarrow> 'a set \<Rightarrow> 'b \<Rightarrow> 'b"  ("(3\<Sqinter>_\<in>_./ _)" [0, 0, 10] 10)
end
unbundle no_UTP_lattice_syntax
(* unbundle no_lattice_syntax *)
print_bundles

(* This wouldn't be parsed correctly
term "\<bottom>"
*)

(* Switch on lattice syntax from HOL *)
unbundle lattice_syntax
term "\<bottom>"

declare [[show_types]]

subsection \<open> Iverson Bracket \<close>

definition iverson_bracket :: "'s pred \<Rightarrow> ('s \<Rightarrow> \<real>)"  where 
[expr_defs]: "iverson_bracket P = (if P then 1 else 0)\<^sub>e"

syntax 
  "_e_iverson_bracket" :: "logic \<Rightarrow> logic" ("\<lbrakk>_\<rbrakk>\<^sub>\<I>\<^sub>e" 150)
  "_iverson_bracket" :: "logic \<Rightarrow> logic" ("\<lbrakk>_\<rbrakk>\<^sub>\<I>" 150)

translations
  "_e_iverson_bracket P" == "CONST iverson_bracket (P)\<^sub>e"
  "_iverson_bracket P" == "CONST iverson_bracket P"

(* Declare your Iverson brackets operator as an expression constructor, to stop it being lifted *)
expr_constructor iverson_bracket

lemma iverson_bracket_true: "\<lbrakk>true\<rbrakk>\<^sub>\<I> = (1)\<^sub>e"
  apply (simp add: iverson_bracket_def)
  by (simp add: true_pred_def)

lemma iverson_bracket_false: "\<lbrakk>false\<rbrakk>\<^sub>\<I> = (0)\<^sub>e"
  apply (simp add: iverson_bracket_def)
  by (simp add: false_pred_def)

lemma iverson_bracket_mono: "\<lbrakk> (P) \<sqsupseteq> (Q) \<rbrakk> \<Longrightarrow> \<lbrakk>P\<rbrakk>\<^sub>\<I> \<le> \<lbrakk>Q\<rbrakk>\<^sub>\<I>"
  apply (simp add: ref_by_pred_is_leq)
  apply (simp add: iverson_bracket_def)
  apply (intro le_funI)
  by auto

lemma iverson_bracket_conj: "\<lbrakk>P \<and> Q\<rbrakk>\<^sub>\<I>\<^sub>e = (\<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e * \<lbrakk>Q\<rbrakk>\<^sub>\<I>\<^sub>e)\<^sub>e"
  by (expr_auto)

lemma iverson_bracket_conj1 : "\<lbrakk>\<lambda>s. (a \<le> s \<and> s \<le> b)\<rbrakk>\<^sub>\<I> = (\<lbrakk>\<lambda>s. a \<le> s\<rbrakk>\<^sub>\<I> * \<lbrakk>\<lambda>s. s \<le> b\<rbrakk>\<^sub>\<I>)\<^sub>e"
  by (expr_auto)

lemma iverson_bracket_disj: "\<lbrakk>P \<or> Q\<rbrakk>\<^sub>\<I>\<^sub>e = (\<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e + \<lbrakk>Q\<rbrakk>\<^sub>\<I>\<^sub>e - (\<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e * \<lbrakk>Q\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e"
  by (expr_auto)                          

lemma iverson_bracket_not: "\<lbrakk>\<not>P\<rbrakk>\<^sub>\<I>\<^sub>e = (1 - \<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)\<^sub>e"
  by (expr_auto)

lemma iverson_bracket_plus: "(\<lbrakk>\<lambda>s. s \<in> A\<rbrakk>\<^sub>\<I> + \<lbrakk>\<lambda>s. s \<in> B\<rbrakk>\<^sub>\<I>)\<^sub>e = (\<lbrakk>\<lambda>s. s \<in> A \<inter> B\<rbrakk>\<^sub>\<I> + \<lbrakk>\<lambda>s. s \<in> A \<union> B\<rbrakk>\<^sub>\<I>)\<^sub>e"
  by (expr_auto)

lemma iverson_bracket_inter : "\<lbrakk>\<lambda>s. s \<in> A \<inter> B\<rbrakk>\<^sub>\<I> = (\<lbrakk>\<lambda>s. s \<in> A\<rbrakk>\<^sub>\<I> * \<lbrakk>\<lambda>s. s \<in> B\<rbrakk>\<^sub>\<I>)\<^sub>e"
  by (expr_auto)

(* Infinite products give 1 (instead of 0), no matter how P is defined. *)
lemma infinite_prod_is_1:
  fixes P::"'b \<Rightarrow> \<real>"
  assumes "\<not> finite (UNIV::'b set)"
  shows "(\<Prod> m|True. (P m)) = (1::\<real>)"
  using assms by force

(* Infinite sums give 0, no matter how P is defined. *)
lemma infinite_sum_is_0:
  fixes P::"'b \<Rightarrow> \<real>"
  assumes "\<not> finite (UNIV::'b set)"
  shows "(\<Sum> m|True. (P m)) = (0::\<real>)"
  using assms by auto

(* TODO: is this theorem only valid for finite (type of m)? *)
lemma iverson_bracket_forall_prod:
  fixes P::"'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "finite (UNIV::'b set)"
  shows "\<lbrakk>(\<forall>m. P m)\<rbrakk>\<^sub>\<I>\<^sub>e = (\<Prod> m|True. (\<lbrakk>(P \<guillemotleft>m\<guillemotright>)\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e"
  apply (expr_auto)
proof -
  fix x::"'a" and xa::"'b"
  assume a1: "\<not> P x xa"
  show "(\<Prod>m::'b\<in>UNIV. if P x m then 1::\<real> else (0::\<real>)) = (0::\<real>)"
    apply (rule prod_zero)
    apply (simp add: assms)
    using a1 by auto
qed

text \<open> We use @{text "\<Sum>\<^sub>\<infinity>"} (@{term "infsum"}) to take into account infinite sets that satisfy @{text "P"}. 
For this case, the summation is just equal to 0. Then this lemma is not true, and so we have added 
a finite assumption.
\<close>
lemma iverson_bracket_exist_sum:
  fixes P::"'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "`finite {m. P m}`"
  shows "\<lbrakk>(\<exists>m. P m)\<rbrakk>\<^sub>\<I>\<^sub>e = (\<lambda>s. (min (1::\<real>) ((\<Sum>\<^sub>\<infinity> m. (\<lbrakk>(P \<guillemotleft>m\<guillemotright>)\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e s)))"
  apply (expr_auto)
  apply (subst infsum_constant_finite_states)
  using assms apply (simp add: taut_def)
  by (smt (verit, del_insts) assms SEXP_def taut_def mem_Collect_eq real_of_card sum_nonneg_leq_bound)

lemma iverson_bracket_exist_sum_1:
  fixes P::"'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "finite (UNIV::'b set)"
  shows "\<lbrakk>(\<exists>m. P m)\<rbrakk>\<^sub>\<I>\<^sub>e = (1 - (\<Prod> m|True. (\<lbrakk>(\<not>P \<guillemotleft>m\<guillemotright>)\<rbrakk>\<^sub>\<I>\<^sub>e)))\<^sub>e"
  apply (expr_auto)
  using assms by auto

(* The use of @{term card} implies finite *)
lemma iverson_bracket_card:
  fixes P::"'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "`finite ({m::'b. P m})`"
  shows "(card {m. P m})\<^sub>e = (\<Sum>\<^sub>\<infinity> m. (\<lbrakk>(P \<guillemotleft>m\<guillemotright>)\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e"
  apply (expr_auto)
  apply (subst infsum_constant_finite_states)
  using assms apply (simp add: taut_def)
  by force

text \<open> With the Iverson bracket, summation with index (LHS) can be defined without its index (RHS). 
As Donald E. Knuth mentioned in ``Two Notes on Notation'', the summation without indices (or limits) 
is better (not easily make a mistake when dealing with its index). \<close>
lemma iverson_bracket_summation:
  fixes P::"'s \<Rightarrow> bool" and f :: "'s \<Rightarrow> \<real>"
  shows "(\<Sum>\<^sub>\<infinity> k|P k. (f)\<^sub>e k) = (\<Sum>\<^sub>\<infinity> k. (f * \<lbrakk>P\<rbrakk>\<^sub>\<I>)\<^sub>e k)"
  by (simp add: infsum_mult_subset_right iverson_bracket_def)

definition nat_of_real_1 :: "\<real> \<Rightarrow> nat" where
"nat_of_real_1 r = (if r = (1::\<real>) then (1) else 0)"

lemma iverson_bracket_product:
  fixes P::"'s \<Rightarrow> bool"
  assumes "finite (UNIV::'s set)"
  shows "(\<Prod> m|P m. f m) = (\<Prod> m|True. (f ^ (\<guillemotleft>nat_of_real_1\<guillemotright> (\<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)))\<^sub>e m)"
proof -
  let ?P = "\<lambda>m. (if P m then 1::\<real> else (0::\<real>))"
  let ?Q = "\<lambda>r. (if r = (1::\<real>) then 1::\<nat> else (0::\<nat>))"
  have f1: "(\<Prod>m::'s\<in>UNIV. f m ^ (?Q (?P m))) = (\<Prod>m::'s\<in>{m. \<not> P m} \<union> {m. P m}. f m ^ (?Q (?P m)))"
    by (simp add: Un_def)
  have f2: "... = (\<Prod>m::'s\<in>{m. \<not> P m}. f m ^ (?Q (?P m))) * (\<Prod>m::'s\<in>{m. P m}. f m ^ (?Q (?P m)))"
    apply (subst prod.union_inter_neutral)
    apply (meson assms rev_finite_subset subset_UNIV)
    apply (meson assms rev_finite_subset subset_UNIV)
    apply force
    by auto
  show ?thesis
    apply (simp add: expr_defs)
    apply (simp add: nat_of_real_1_def)
    using f1 f2 by auto
qed

lemma max_iverson_bracket:
  "(max x y)\<^sub>e = (x * (\<lbrakk>x > y\<rbrakk>\<^sub>\<I>\<^sub>e) + y * (\<lbrakk>x \<le> y\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e"
  by (expr_auto)

lemma min_iverson_bracket:
  "(min x y)\<^sub>e = (x * (\<lbrakk>x \<le> y\<rbrakk>\<^sub>\<I>\<^sub>e) + y * (\<lbrakk>x > y\<rbrakk>\<^sub>\<I>\<^sub>e))\<^sub>e"
  by (expr_auto)

lemma floor_iverson_bracket:
  "(real_of_int \<lfloor>x\<rfloor>)\<^sub>e = (\<Sum>\<^sub>\<infinity> n. n * \<lbrakk>((real_of_int) \<guillemotleft>n\<guillemotright> \<le> x \<and> x < (real_of_int) (\<guillemotleft>n\<guillemotright> + 1))\<rbrakk>\<^sub>\<I>\<^sub>e)\<^sub>e"
  apply (expr_auto)
  apply (subst infsum_mult_subset_right)
proof -
  fix xa
  have "{v\<^sub>0::\<int>. real_of_int v\<^sub>0 \<le> x xa \<and> x xa < real_of_int v\<^sub>0 + (1::\<real>)} = {\<lfloor>x xa\<rfloor>}"
    by (smt (verit) Collect_cong floor_split singleton_conv)
  then show "real_of_int \<lfloor>x xa\<rfloor> =
       infsum real_of_int {v\<^sub>0::\<int>. real_of_int v\<^sub>0 \<le> x xa \<and> x xa < real_of_int v\<^sub>0 + (1::\<real>)}"
    by simp
qed

lemma ceiling_iverson_bracket:
  "(real_of_int \<lceil>x\<rceil>)\<^sub>e = (\<Sum>\<^sub>\<infinity> n. n * \<lbrakk>((real_of_int) \<guillemotleft>n - 1\<guillemotright> < x \<and> x \<le> (real_of_int) (\<guillemotleft>n\<guillemotright>))\<rbrakk>\<^sub>\<I>\<^sub>e)\<^sub>e"
  apply (expr_auto)
  apply (subst infsum_mult_subset_right)
proof -
  fix xa
  have "{v\<^sub>0::\<int>. real_of_int v\<^sub>0 - (1::\<real>) < x xa \<and> x xa \<le> real_of_int v\<^sub>0} = {\<lceil>x xa\<rceil>}"
    by (smt (verit) Collect_cong ceiling_split singleton_conv)
  then show "real_of_int \<lceil>x xa\<rceil> =
       infsum real_of_int {v\<^sub>0::\<int>. real_of_int v\<^sub>0 - (1::\<real>) < x xa \<and> x xa \<le> real_of_int v\<^sub>0}"
    by simp
qed

subsection \<open> Inverse Iverson Bracket \<close>
text \<open> The inverse bracket of @{text N} holds in the states where @{text N} is
  positive. It is the predicate @{text R} such that, for every predicate
  @{text P}, @{text R} implies @{text P} exactly when @{text N} is at most the
  bracket of @{text P} (@{text iverson_bracket_inv_pos_galois}). Such an @{text R}
  exists only if @{text "N \<le> 1"}, because @{text R} implies itself while a
  bracket never exceeds 1, so that law assumes the bound. The definition
  itself needs no bound. \<close>

definition iverson_bracket_inv :: "('s \<Rightarrow> \<real>) \<Rightarrow> 's pred" ("\<^bold>\<langle>_\<^bold>\<rangle>\<^sub>\<I>") where 
"iverson_bracket_inv N = (\<lambda>s. N s > 0)"

expr_constructor iverson_bracket_inv

lemma iverson_bracket_inv_gt0: "\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> = (\<lambda>s. N s > 0)"
  by (simp add: iverson_bracket_inv_def)

text \<open> The Galois property of the inverse bracket. \<close>

lemma iverson_bracket_inv_pos_galois:
  assumes "\<And>s. N s \<le> 1"
  shows "(\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> P) = `(N \<le> \<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)`"
  unfolding iverson_bracket_inv_def
  using assms
  apply (auto simp add: taut_def iverson_bracket_def SEXP_def ref_by_fun_def le_fun_def ref_by_bool_def split: if_splits)
  apply (smt (verit))+
  done

text \<open> The corresponding @{text THE} form: the inverse bracket is the unique predicate
  whose implications are characterised by the bracket, when @{text "N \<le> 1"}. \<close>

lemma iverson_bracket_inv_pos:
  assumes "\<And>s. N s \<le> 1"
  shows "\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> = (THE R. \<forall>P::'s pred. (R \<sqsupseteq> P) = `(N \<le> \<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)`)"
proof (rule sym, rule the_equality)
  show "\<forall>P. (\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> P) = `(N \<le> \<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)`"
    by (intro allI iverson_bracket_inv_pos_galois assms)
next
  fix R assume R: "\<forall>P. (R \<sqsupseteq> P) = `(N \<le> \<lbrakk>P\<rbrakk>\<^sub>\<I>\<^sub>e)`"
  have E: "\<And>P. (R \<sqsupseteq> P) = (\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> P)"
  proof -
    fix P show "(R \<sqsupseteq> P) = (\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> P)"
      using R iverson_bracket_inv_pos_galois[of N P, OF assms] by simp
  qed
  show "R = \<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I>"
    using E[of R] E[of "\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I>"] by (auto simp add: ref_by_fun_def ref_by_bool_def fun_eq_iff)
qed

lemma false_0: "\<lbrakk>false\<rbrakk>\<^sub>\<I> = (0)\<^sub>e"
  by (pred_simp)

lemma iverson_bracket_inv_1: "\<^bold>\<langle>(1)\<^sub>e\<^bold>\<rangle>\<^sub>\<I> = true"
  by (subst iverson_bracket_inv_gt0) (auto simp add: SEXP_def true_pred_def)

lemma iverson_bracket_inv_0: "\<^bold>\<langle>(0)\<^sub>e\<^bold>\<rangle>\<^sub>\<I> = false"
  by (subst iverson_bracket_inv_gt0) (auto simp add: SEXP_def false_pred_def)

lemma iverson_bracket_approximate_inverse:
  assumes "\<And>s. N s \<le> 1"
  shows "`N \<le> \<lbrakk>\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I>\<rbrakk>\<^sub>\<I>\<^sub>e`"
  using assms by (auto simp add: iverson_bracket_inv_gt0 taut_def iverson_bracket_def SEXP_def)

lemma iverson_bracket_inv_approximate_inverse: "\<^bold>\<langle>\<lbrakk>P\<rbrakk>\<^sub>\<I>\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> P"
  by (subst iverson_bracket_inv_gt0)
     (auto simp add: iverson_bracket_def SEXP_def ref_by_fun_def ref_by_bool_def)

lemma iverson_bracket_inv_N_0:
  assumes "`N \<ge> 0`" and "\<And>s. N s \<le> 1"
  shows "`\<not>(\<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I>)` = `N = 0`"
  using assms by (auto simp add: iverson_bracket_inv_gt0 taut_def SEXP_def order_less_le)

lemma iverson_bracket_inv_mono:
  assumes "`(M \<le> N)`" and "\<And>s. N s \<le> 1"
  shows "\<^bold>\<langle>M\<^bold>\<rangle>\<^sub>\<I> \<sqsupseteq> \<^bold>\<langle>N\<^bold>\<rangle>\<^sub>\<I>"
proof -
  have le: "\<And>s. M s \<le> N s"
    using assms(1) by (simp add: taut_def SEXP_def)
  have M1: "\<And>s. M s \<le> 1"
    using le assms(2) order_trans by blast
  show ?thesis
    using le by (auto simp add: iverson_bracket_inv_gt0
        ref_by_fun_def ref_by_bool_def intro: less_le_trans)
qed

end
