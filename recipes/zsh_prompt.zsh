linger_attention_sample() {
  local last_status=$?
  linger_attention=
  (( $+commands[linger] )) && linger_attention=$(command linger ls --summary 2>/dev/null)
  return $last_status
}
autoload -Uz add-zsh-hook
add-zsh-hook precmd linger_attention_sample
setopt prompt_subst
RPROMPT+='${linger_attention}'
